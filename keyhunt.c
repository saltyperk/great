#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>
#include <time.h>
#include <openssl/evp.h>
#include <openssl/bn.h>
#include <openssl/ec.h>
#include <openssl/obj_mac.h>
#include <unistd.h>

// Globals
volatile int found = 0;
volatile int stop_status = 0;
volatile unsigned long long total_keys = 0;
pthread_mutex_t lock;
char target_hash160[41];
unsigned char target_hash160_bin[20];
int num_threads;
time_t start_time;

// Curve group (shared, read-only after init)
EC_GROUP *group = NULL;
BIGNUM *order = NULL;

typedef struct {
    int thread_id;
    BIGNUM *start;
    BIGNUM *end;
} ThreadData;

void hex_to_bin(const char *hex, unsigned char *bin, int len) {
    for (int i = 0; i < len; i++) {
        sscanf(hex + 2*i, "%2hhx", &bin[i]);
    }
}

void bin_to_hex(const unsigned char *bin, int len, char *hex) {
    for (int i = 0; i < len; i++) {
        sprintf(hex + i*2, "%02x", bin[i]);
    }
    hex[len*2] = '\0';
}

// Fast SHA256
void sha256(const unsigned char *data, size_t len, unsigned char *out) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    EVP_DigestInit_ex(ctx, EVP_sha256(), NULL);
    EVP_DigestUpdate(ctx, data, len);
    EVP_DigestFinal_ex(ctx, out, NULL);
    EVP_MD_CTX_free(ctx);
}

// Fast RIPEMD160
void ripemd160(const unsigned char *data, size_t len, unsigned char *out) {
    EVP_MD_CTX *ctx = EVP_MD_CTX_new();
    EVP_MD *md = EVP_MD_fetch(NULL, "RIPEMD160", NULL);
    EVP_DigestInit_ex(ctx, md, NULL);
    EVP_DigestUpdate(ctx, data, len);
    EVP_DigestFinal_ex(ctx, out, NULL);
    EVP_MD_free(md);
    EVP_MD_CTX_free(ctx);
}

// HASH160 = RIPEMD160(SHA256(data))
void hash160(const unsigned char *data, size_t len, unsigned char *out) {
    unsigned char sha[32];
    sha256(data, len, sha);
    ripemd160(sha, 32, out);
}

// Get compressed pubkey from EC_POINT
int point_to_pubkey(const EC_POINT *point, unsigned char *pubkey) {
    BN_CTX *ctx = BN_CTX_new();
    size_t len = EC_POINT_point2oct(group, point, POINT_CONVERSION_COMPRESSED, 
                                     pubkey, 33, ctx);
    BN_CTX_free(ctx);
    return (int)len;
}

// Hash160 to address
void hash160_to_address(const unsigned char *h160, char *address) {
    unsigned char data[25];
    unsigned char hash1[32], hash2[32];
    
    data[0] = 0x00;
    memcpy(data + 1, h160, 20);
    
    sha256(data, 21, hash1);
    sha256(hash1, 32, hash2);
    memcpy(data + 21, hash2, 4);
    
    const char *alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    char temp[50];
    int temp_len = 0;
    
    BIGNUM *bn = BN_new();
    BIGNUM *bn58 = BN_new();
    BIGNUM *dv = BN_new();
    BIGNUM *rem = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    
    BN_bin2bn(data, 25, bn);
    BN_set_word(bn58, 58);
    
    while (!BN_is_zero(bn)) {
        BN_div(dv, rem, bn, bn58, ctx);
        temp[temp_len++] = alphabet[BN_get_word(rem)];
        BN_copy(bn, dv);
    }
    
    for (int i = 0; i < 25 && data[i] == 0; i++)
        temp[temp_len++] = '1';
    
    for (int i = 0; i < temp_len; i++)
        address[i] = temp[temp_len - 1 - i];
    address[temp_len] = '\0';
    
    BN_free(bn); BN_free(bn58); BN_free(dv); BN_free(rem);
    BN_CTX_free(ctx);
}

// Address to hash160
int address_to_hash160(const char *addr, char *h160_hex) {
    const char *alphabet = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
    
    BIGNUM *bn = BN_new();
    BIGNUM *bn58 = BN_new();
    BIGNUM *tmp = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    
    BN_zero(bn);
    BN_set_word(bn58, 58);
    
    for (int i = 0; addr[i]; i++) {
        char *p = strchr(alphabet, addr[i]);
        if (!p) { BN_free(bn); BN_free(bn58); BN_free(tmp); BN_CTX_free(ctx); return 0; }
        BN_mul(tmp, bn, bn58, ctx);
        BN_add_word(tmp, p - alphabet);
        BN_copy(bn, tmp);
    }
    
    unsigned char bin[25] = {0};
    int len = BN_num_bytes(bn);
    BN_bn2bin(bn, bin + (25 - len));
    
    bin_to_hex(bin + 1, 20, h160_hex);
    
    BN_free(bn); BN_free(bn58); BN_free(tmp); BN_CTX_free(ctx);
    return 1;
}

// FAST worker thread using incremental addition
void *search_thread(void *arg) {
    ThreadData *data = (ThreadData *)arg;
    
    BN_CTX *ctx = BN_CTX_new();
    
    // Get generator point
    const EC_POINT *G = EC_GROUP_get0_generator(group);
    
    // Compute starting point: P = G * start
    EC_POINT *P = EC_POINT_new(group);
    EC_POINT_mul(group, P, data->start, NULL, NULL, ctx);
    
    // Precompute G for fast addition
    EC_POINT *G_copy = EC_POINT_dup(G, group);
    
    unsigned char pubkey[33];
    unsigned char h160[20];
    
    BIGNUM *current = BN_dup(data->start);
    BIGNUM *one = BN_new();
    BN_one(one);
    
    unsigned long long local_count = 0;
    unsigned long long batch = 0;
    
    while (BN_cmp(current, data->end) <= 0 && !found) {
        // Get compressed public key from current point
        EC_POINT_point2oct(group, P, POINT_CONVERSION_COMPRESSED, pubkey, 33, ctx);
        
        // Compute HASH160
        hash160(pubkey, 33, h160);
        
        // Compare with target (fast binary compare)
        if (memcmp(h160, target_hash160_bin, 20) == 0) {
            found = 1;
            
            char *pk_hex = BN_bn2hex(current);
            char h160_hex[41];
            char address[50];
            
            bin_to_hex(h160, 20, h160_hex);
            hash160_to_address(h160, address);
            
            printf("\n\n");
            printf("╔═══════════════════════════════════════════════════════════╗\n");
            printf("║                    KEY FOUND!                             ║\n");
            printf("╠═══════════════════════════════════════════════════════════╣\n");
            printf("║ Private Key: %-45s ║\n", pk_hex);
            printf("║ Hash160:     %-45s ║\n", h160_hex);
            printf("║ Address:     %-45s ║\n", address);
            printf("║ Thread:      %-45d ║\n", data->thread_id);
            printf("╚═══════════════════════════════════════════════════════════╝\n");
            
            FILE *f = fopen("FOUND.txt", "w");
            if (f) {
                fprintf(f, "Private Key: %s\n", pk_hex);
                fprintf(f, "Address: %s\n", address);
                fprintf(f, "Hash160: %s\n", h160_hex);
                fclose(f);
            }
            
            OPENSSL_free(pk_hex);
            break;
        }
        
        // FAST: Just add G to current point (P = P + G)
        EC_POINT_add(group, P, P, G_copy, ctx);
        
        BN_add(current, current, one);
        local_count++;
        batch++;
        
        // Update counter every 10000 keys
        if (batch >= 10000) {
            pthread_mutex_lock(&lock);
            total_keys += batch;
            pthread_mutex_unlock(&lock);
            batch = 0;
        }
    }
    
    pthread_mutex_lock(&lock);
    total_keys += batch;
    pthread_mutex_unlock(&lock);
    
    EC_POINT_free(P);
    EC_POINT_free(G_copy);
    BN_free(current);
    BN_free(one);
    BN_CTX_free(ctx);
    
    return NULL;
}

// Status thread
void *status_thread(void *arg) {
    (void)arg;
    unsigned long long last_keys = 0;
    
    while (!found && !stop_status) {
        sleep(1);
        if (found || stop_status) break;
        
        pthread_mutex_lock(&lock);
        unsigned long long keys = total_keys;
        pthread_mutex_unlock(&lock);
        
        unsigned long long speed = keys - last_keys;
        last_keys = keys;
        
        time_t now = time(NULL);
        double elapsed = difftime(now, start_time);
        
        // Format large numbers
        char keys_str[32], speed_str[32];
        if (keys >= 1000000) {
            sprintf(keys_str, "%.2fM", keys / 1000000.0);
        } else if (keys >= 1000) {
            sprintf(keys_str, "%.2fK", keys / 1000.0);
        } else {
            sprintf(keys_str, "%llu", keys);
        }
        
        if (speed >= 1000000) {
            sprintf(speed_str, "%.2fM", speed / 1000000.0);
        } else if (speed >= 1000) {
            sprintf(speed_str, "%.2fK", speed / 1000.0);
        } else {
            sprintf(speed_str, "%llu", speed);
        }
        
        printf("\r[%s keys] [%s keys/s] [%.0fs]      ", keys_str, speed_str, elapsed);
        fflush(stdout);
    }
    return NULL;
}

void print_banner(void) {
    printf("\n");
    printf("╔═══════════════════════════════════════════════╗\n");
    printf("║     BTC Key Hunter FAST - Termux Edition      ║\n");
    printf("║        Incremental Point Addition             ║\n");
    printf("╚═══════════════════════════════════════════════╝\n");
    printf("\n");
}

int main(void) {
    print_banner();
    
    // Initialize EC group (secp256k1)
    group = EC_GROUP_new_by_curve_name(NID_secp256k1);
    if (!group) {
        printf("[!] Failed to create EC group\n");
        return 1;
    }
    
    order = BN_new();
    EC_GROUP_get_order(group, order, NULL);
    
    char start_hex[65], end_hex[65], target_input[100];
    
    printf("[?] Range START (hex): ");
    scanf("%64s", start_hex);
    
    printf("[?] Range END (hex): ");
    scanf("%64s", end_hex);
    
    printf("[?] Target (address/hash160): ");
    scanf("%99s", target_input);
    
    printf("[?] Threads (1-8): ");
    scanf("%d", &num_threads);
    
    if (num_threads < 1) num_threads = 1;
    if (num_threads > 8) num_threads = 8;
    
    // Parse target
    if (strlen(target_input) < 40) {
        if (!address_to_hash160(target_input, target_hash160)) {
            printf("[!] Invalid address\n");
            return 1;
        }
        printf("[+] Hash160: %s\n", target_hash160);
    } else {
        strncpy(target_hash160, target_input, 40);
        target_hash160[40] = '\0';
    }
    
    // Convert target to binary for fast comparison
    hex_to_bin(target_hash160, target_hash160_bin, 20);
    
    // Parse ranges
    BIGNUM *range_start = BN_new();
    BIGNUM *range_end = BN_new();
    BN_hex2bn(&range_start, start_hex);
    BN_hex2bn(&range_end, end_hex);
    
    // Calculate range per thread
    BIGNUM *total_range = BN_new();
    BIGNUM *range_per_thread = BN_new();
    BN_CTX *ctx = BN_CTX_new();
    
    BN_sub(total_range, range_end, range_start);
    
    BIGNUM *bn_threads = BN_new();
    BN_set_word(bn_threads, num_threads);
    BN_div(range_per_thread, NULL, total_range, bn_threads, ctx);
    
    char *s1 = BN_bn2hex(range_start);
    char *s2 = BN_bn2hex(range_end);
    
    printf("\n");
    printf("[*] Range: %s - %s\n", s1, s2);
    printf("[*] Target: %s\n", target_hash160);
    printf("[*] Threads: %d\n", num_threads);
    printf("[*] Mode: Incremental Point Addition (FAST)\n");
    printf("\n[*] Searching...\n\n");
    
    OPENSSL_free(s1);
    OPENSSL_free(s2);
    
    pthread_mutex_init(&lock, NULL);
    
    pthread_t *threads = malloc(sizeof(pthread_t) * num_threads);
    ThreadData *tdata = malloc(sizeof(ThreadData) * num_threads);
    
    start_time = time(NULL);
    
    BIGNUM *tstart = BN_dup(range_start);
    BIGNUM *one = BN_new();
    BN_one(one);
    
    for (int i = 0; i < num_threads; i++) {
        tdata[i].thread_id = i;
        tdata[i].start = BN_dup(tstart);
        
        if (i == num_threads - 1) {
            tdata[i].end = BN_dup(range_end);
        } else {
            tdata[i].end = BN_new();
            BN_add(tdata[i].end, tstart, range_per_thread);
        }
        
        BN_add(tstart, tdata[i].end, one);
        pthread_create(&threads[i], NULL, search_thread, &tdata[i]);
    }
    
    pthread_t status_tid;
    pthread_create(&status_tid, NULL, status_thread, NULL);
    
    for (int i = 0; i < num_threads; i++) {
        pthread_join(threads[i], NULL);
    }
    
    stop_status = 1;
    pthread_join(status_tid, NULL);
    
    time_t end_time = time(NULL);
    double total_time = difftime(end_time, start_time);
    double avg_speed = total_keys / (total_time > 0 ? total_time : 1);
    
    if (!found) {
        printf("\n\n[!] Key not found in range\n");
    }
    
    printf("[*] Total: %llu keys in %.0fs (avg: %.0f keys/s)\n", 
           total_keys, total_time, avg_speed);
    
    // Cleanup
    for (int i = 0; i < num_threads; i++) {
        BN_free(tdata[i].start);
        BN_free(tdata[i].end);
    }
    
    free(threads);
    free(tdata);
    BN_free(range_start);
    BN_free(range_end);
    BN_free(total_range);
    BN_free(range_per_thread);
    BN_free(bn_threads);
    BN_free(tstart);
    BN_free(one);
    BN_free(order);
    BN_CTX_free(ctx);
    EC_GROUP_free(group);
    pthread_mutex_destroy(&lock);
    
    return 0;
}
