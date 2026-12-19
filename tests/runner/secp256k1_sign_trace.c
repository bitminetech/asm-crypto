/* Concrete two-run test. Compare every instruction and every architectural
 * data access, including the linked callees, without hashing or sampling.
 * Requires Unicorn 2.1.4. The code image and symbols come from the linked target. */
#include <unicorn/unicorn.h>
#include <stdio.h>
#if defined(__x86_64__)
#include <immintrin.h>
#endif
#include <stdlib.h>
#include <string.h>

#define CHECK(expr) do { uc_err rc_ = (expr); if (rc_) { \
    fprintf(stderr, "%s failed at line %d\n", uc_strerror(rc_), __LINE__); exit(1); } } while (0)
#define REQUIRE(expr) do { if (!(expr)) { \
    fprintf(stderr, "failed at line %d: %s\n", __LINE__, #expr); exit(1); } } while (0)

enum { LIMIT = 128 * 1024 * 1024 };
static uint64_t *events;
static size_t index_, count;
static unsigned run, macs, muls;
static uint64_t hmac, mul;

enum { IMAGE_SIZE = 8 << 20 };
static const uint64_t base = 0x80000000, key = 0x80900000, top = 0x80a00000;
static const uint64_t hash = 0x80900028, sig = 0x80900048, out = 0x80900098;
static unsigned char rights[IMAGE_SIZE], arguments[4096], frame[4096];

static inline void check_grant(uint64_t address, unsigned width, unsigned kind) {
    unsigned need = !kind ? 4 : kind == UC_MEM_WRITE ? 2 : 1;
    for (unsigned i = 0; i < width; i++) {
        uint64_t p = address + i;
        unsigned grant = p - base < IMAGE_SIZE ? rights[p - base] :
                         p - key < 4096 ? arguments[p - key] :
                         p - (top - 4096) < 4096 ? frame[p - (top - 4096)] : 0;
        if (!(grant & need)) {
            fprintf(stderr, "access outside declared regions at 0x%llx kind %u width %u\n",
                    (unsigned long long)p, kind, width);
            exit(1);
        }
    }
}

static inline void observe(uint64_t addr, unsigned kind, unsigned width) {
    REQUIRE(index_ < LIMIT && addr < (1ULL << 48) && width < 256 && kind < 256);
    check_grant(addr, width, kind);
    uint64_t event = addr | ((uint64_t)width << 48) | ((uint64_t)kind << 56);
    if (!run) events[index_] = event;
    else if (index_ >= count || event != events[index_]) {
        fprintf(stderr, "trace differs at event %zu\n", index_);
        exit(1);
    }
    ++index_;
}

#if defined(__x86_64__)
/* Unicorn 2.1.4 lacks SHA-NI. Only delegate the three register-only
 * instructions to the same hardware operations on a SHA-capable host.
 * Fail on any memory operand, prefix or other unimplemented opcode. */
__attribute__((target("sha")))
static bool sha_registers(uc_engine *uc, void *p) {
    (void)p;
    uint64_t pc;
    unsigned char op[4];
    CHECK(uc_reg_read(uc, UC_X86_REG_RIP, &pc));
    CHECK(uc_mem_read(uc, pc, op, sizeof op));
    if (op[0] != 0x0f || op[1] != 0x38 || op[3] < 0xc0) return false;
    int dst = UC_X86_REG_XMM0 + ((op[3] >> 3) & 7);
    int src = UC_X86_REG_XMM0 + (op[3] & 7);
    __m128i a, b, k;
    CHECK(uc_reg_read(uc, dst, &a));
    CHECK(uc_reg_read(uc, src, &b));
    switch (op[2]) {
    case 0xcb:
        CHECK(uc_reg_read(uc, UC_X86_REG_XMM0, &k));
        a = _mm_sha256rnds2_epu32(a, b, k);
        break;
    case 0xcc: a = _mm_sha256msg1_epu32(a, b); break;
    case 0xcd: a = _mm_sha256msg2_epu32(a, b); break;
    default: return false;
    }
    if (run < 2) observe(pc, 0, sizeof op);
    CHECK(uc_reg_write(uc, dst, &a));
    pc += sizeof op;
    CHECK(uc_reg_write(uc, UC_X86_REG_RIP, &pc));
    return true;
}
#endif

static void instruction(uc_engine *uc, uint64_t pc, uint32_t size, void *p) {
    (void)uc; (void)p;
    macs += pc == hmac;
    muls += pc == mul;
    /* An invalid SHA-NI opcode is reported with a sentinel size. Its
     * handler records it after validating its encoding. */
    if (size && size <= 15) observe(pc, 0, size);
}

static void access_event(uc_engine *uc, uc_mem_type type, uint64_t addr, int size, int64_t value, void *p) {
    (void)uc; (void)p; (void)value;
    observe(addr, type, size);
}

typedef struct {
    uc_arch arch;
    uc_mode mode;
    int key, hash, out, valid, sp, lr, status, pc;
} target;

static const target targets[] = {
    { UC_ARCH_X86, UC_MODE_64, UC_X86_REG_RDI, UC_X86_REG_RSI, UC_X86_REG_RDX, UC_X86_REG_RCX,
      UC_X86_REG_RSP, 0, UC_X86_REG_RAX, UC_X86_REG_RIP },
    { UC_ARCH_ARM64, UC_MODE_ARM, UC_ARM64_REG_X0, UC_ARM64_REG_X1, UC_ARM64_REG_X2, UC_ARM64_REG_X3,
      UC_ARM64_REG_SP, UC_ARM64_REG_LR, UC_ARM64_REG_X0, UC_ARM64_REG_PC },
    { UC_ARCH_RISCV, UC_MODE_RISCV64, UC_RISCV_REG_A0, UC_RISCV_REG_A1, UC_RISCV_REG_A2, UC_RISCV_REG_A3,
      UC_RISCV_REG_SP, UC_RISCV_REG_RA, UC_RISCV_REG_A0, UC_RISCV_REG_PC }
};

/* A separate fault-injection run replaces the first affine x with n+1
 * immediately on return. Keep it out of the unmodified trace comparison. */
static uint64_t return_pc, xy;
static unsigned injected;

static void capture_result(uc_engine *uc, uint64_t pc, uint32_t size, void *data) {
    (void)pc; (void)size;
    target *t = data;
    CHECK(uc_reg_read(uc, t->hash, &xy));
    if (t->lr) CHECK(uc_reg_read(uc, t->lr, &return_pc));
    else {
        uint64_t sp;
        CHECK(uc_reg_read(uc, t->sp, &sp));
        CHECK(uc_mem_read(uc, sp, &return_pc, 8));
    }
    CHECK(uc_emu_stop(uc));
}

static void replace_x(uc_engine *uc, uint64_t pc, uint32_t size, void *data) {
    (void)size; (void)data;
    static const uint64_t replacement[] = {
        0xbfd25e8cd0364142, 0xbaaedce6af48a03b, 0xfffffffffffffffe, 0xffffffffffffffff
    };
    REQUIRE(pc == return_pc);
    if (!injected++) CHECK(uc_mem_write(uc, xy, replacement, sizeof replacement));
}

static void execute_cases(target t, uint64_t entry, uint64_t affine, FILE *records,
                          unsigned char *image, int signing, int rejected) {
    uc_engine *uc;
    const uint64_t end = base + 0x8000;
    unsigned bound = t.arch == UC_ARCH_X86 ? (signing ? 1992 : 1816) :
                     t.arch == UC_ARCH_ARM64 ? (signing ? 2032 : 1856) : (signing ? 2112 : 1936);
    memset(arguments, 0, sizeof arguments);
    memset(arguments, 1, signing ? 32 : 33);
    memset(arguments + (hash - key), 1, 32);
    if (!signing) memset(arguments + (sig - key), 1, 64);
    memset(arguments + (out - key), 3, signing ? 64 : 8);
    memset(frame, 0, sizeof frame);
    memset(frame + sizeof frame - bound, 3, bound);
    if (!t.lr) memset(frame + sizeof frame - 8, 1, 8);
    const size_t length = signing ? 136 : 145, input = signing ? 64 : 129;
    const unsigned cases = signing ? 161 : 897;
    const unsigned runs = rejected ? 2 : cases + 1;
    rewind(records);
    const size_t limit = 8 << 20;
    unsigned char row[145], first[64], initial[4096], result[4096], stack[4096];
    CHECK(uc_open(t.arch, t.mode, &uc));
    CHECK(uc_mem_map(uc, base, limit, UC_PROT_READ | UC_PROT_EXEC));
    CHECK(uc_mem_write(uc, base, image, limit));
    CHECK(uc_mem_map(uc, key, 4096, UC_PROT_READ | UC_PROT_WRITE));
    CHECK(uc_mem_map(uc, top - 4096, 4096, UC_PROT_READ | UC_PROT_WRITE));
#if defined(__x86_64__)
    uc_hook sha;
    if (t.arch == UC_ARCH_X86)
        CHECK(uc_hook_add(uc, &sha, UC_HOOK_INSN_INVALID, sha_registers, NULL, 1, 0));
#endif
    uc_hook code, mem;
    CHECK(uc_hook_add(uc, &code, UC_HOOK_CODE, instruction, NULL, 1, 0));
    CHECK(uc_hook_add(uc, &mem, UC_HOOK_MEM_READ | UC_HOOK_MEM_WRITE, access_event, NULL, 1, 0));
    for (run = 0; run < runs; ++run) {
        int fault = signing && run == cases;
        if (run == 2) {
            CHECK(uc_hook_del(uc, code));
            CHECK(uc_hook_del(uc, mem));
            CHECK(uc_ctl_remove_cache(uc, base, base + limit));
        }
        if (fault) {
            REQUIRE(fgetc(records) == EOF && !ferror(records));
            rewind(records);
        }
        /* Verification uses public inputs. Repeat the same record with
         * different private stack and output contents. */
        if (signing || run != 1) {
            do {
                REQUIRE(fread(row, 1, length, records) == length);
            } while (rejected && !row[input]);
        }
        if (!run) memcpy(first, row, 64);
        if (signing && run == 1) {
            REQUIRE(memcmp(first, row, 32));
            if (!rejected) REQUIRE(memcmp(first + 32, row + 32, 32));
        }
        uint64_t expected, status, pc;
        memcpy(&expected, row + input, 8);
        if (run < 2) REQUIRE(expected == (rejected ? (signing ? 4u : 5u) : 0u));
        if (fault) expected = 23;
        memset(initial, run & 1 ? 0xaa : 0x55, sizeof initial);
        memset(stack, run & 1 ? 0x33 : 0xcc, sizeof stack);
        memcpy(initial, row, signing ? 32 : 33);
        memcpy(initial + (hash - key), row + (signing ? 32 : 33), 32);
        if (!signing) memcpy(initial + (sig - key), row + 65, 64);
        CHECK(uc_mem_write(uc, top - 4096, stack, sizeof stack));
        CHECK(uc_mem_write(uc, key, initial, sizeof initial));
        CHECK(uc_reg_write(uc, t.key, &key));
        CHECK(uc_reg_write(uc, t.hash, &hash));
        CHECK(uc_reg_write(uc, t.out, signing ? &out : &sig));
        if (!signing) CHECK(uc_reg_write(uc, t.valid, &out));
        uint64_t sp = top;
        if (t.lr) CHECK(uc_reg_write(uc, t.lr, &end));
        else {
            sp -= 8;
            CHECK(uc_mem_write(uc, sp, &end, 8));
        }
        CHECK(uc_reg_write(uc, t.sp, &sp));
        index_ = macs = muls = 0;
        uint64_t start = entry;
        if (fault) {
            uc_hook capture, replace;
            CHECK(uc_hook_add(uc, &capture, UC_HOOK_CODE, capture_result, &t, affine, affine));
            CHECK(uc_ctl_remove_cache(uc, base, base + limit));
            CHECK(uc_emu_start(uc, entry, end, 0, 0));
            REQUIRE(return_pc && xy);
            CHECK(uc_hook_del(uc, capture));
            CHECK(uc_hook_add(uc, &replace, UC_HOOK_CODE, replace_x, NULL, return_pc, return_pc));
            CHECK(uc_ctl_remove_cache(uc, base, base + limit));
            start = affine;
        }
        CHECK(uc_emu_start(uc, start, end, 0, 0));
        CHECK(uc_reg_read(uc, t.status, &status));
        CHECK(uc_reg_read(uc, t.pc, &pc));
        CHECK(uc_mem_read(uc, key, result, sizeof result));
        if (!expected) memcpy(initial + (out - key), row + input + 8, signing ? 64 : 8);
        REQUIRE(status == expected && pc == end && !memcmp(result, initial, sizeof result));
        if (fault) REQUIRE(injected == 16);
        if (run < 2) {
            if (rejected) REQUIRE(macs == 0 && muls == 0);
            else REQUIRE(macs == (signing ? 52u : 0u) && muls == (signing ? 16u : 2u));
            if (run) REQUIRE(index_ == count);
            else count = index_;
        }
    }
    if (rejected) {
        printf("%s rejected keys: %zu matching events\n", signing ? "sign" : "verify", count);
        CHECK(uc_close(uc));
        return;
    }
    if (!signing) REQUIRE(fgetc(records) == EOF && !ferror(records));
    printf("%s: %zu matching events, %u records passed%s\n",
           signing ? "sign" : "verify", count, cases, signing ? " plus injected status 23" : "");
    fflush(stdout);
    CHECK(uc_close(uc));
}

int main(int argc, char **argv) {
    REQUIRE(argc == 10);
    unsigned isa = atoi(argv[1]);
    REQUIRE(isa < sizeof targets / sizeof *targets);
    uint64_t sign = strtoull(argv[2], NULL, 16);
    hmac = strtoull(argv[3], NULL, 16);
    mul = strtoull(argv[4], NULL, 16);
    uint64_t affine = strtoull(argv[5], NULL, 16), verify = strtoull(argv[6], NULL, 16);
    FILE *program = fopen(argv[7], "rb"), *signs = fopen(argv[8], "rb"), *checks = fopen(argv[9], "rb");
    REQUIRE(program && signs && checks);
    const size_t size = 8 << 20;
    unsigned char *image = malloc(size);
    events = malloc((size_t)LIMIT * sizeof *events);
    REQUIRE(image && events && fread(image, 1, size, program) == size);
    REQUIRE(fread(rights, 1, size, program) == size && fgetc(program) == EOF);
    fclose(program);
    execute_cases(targets[isa], sign, affine, signs, image, 1, 1);
    execute_cases(targets[isa], verify, affine, checks, image, 0, 1);
    execute_cases(targets[isa], sign, affine, signs, image, 1, 0);
    execute_cases(targets[isa], verify, affine, checks, image, 0, 0);
    free(events);
    free(image);
    fclose(signs);
    fclose(checks);
    return 0;
}
