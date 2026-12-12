import Proofs.KzgFrPow.RISCVInitValues
import Proofs.KzgFrPow.WordLayout

set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse (decodeValue encodeValue encode_decodeValue encode_one one_words_value oneWords encoded_canonical bitsFromHigh appendBit)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

theorem Invocation.operand_contains {base : Addr} (c : Invocation base) (p : Addr)
    (h : (operandSlots c.cpu).Contains p) : (totalStack c.cpu).Contains p :=
  regionSlice_inside _ 0 176 c.stack_extent (by change 176 ≤ 288; decide) p h

attribute [local irreducible] readyScan powerFrame

private theorem bit_at_byte (m : Arm64.Memory) (p : Addr) :
    (Access.read p .byte).permitted m = m.canRead p 1 ∧ (Access.write p .byte).permitted m = m.canWrite p 1 := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]

theorem Invocation.memory_word_after_setup {base : Addr} (c : Invocation base)
    (region : Region) (extent : region.Valid) (apart : (totalStack c.cpu).Disjoint region) (off : Nat)
    (fits : off + 8 ≤ region.bytes) :
    (readyScan c.cpu).mem.read64 (region.base + BitVec.ofNat 64 off) =
      c.cpu.mem.read64 (region.base + BitVec.ofNat 64 off) := by
  apply read64_eq_of_cells
  intro i
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply c.scan_cell
  intro stack
  exact apart _ ⟨stack, caller_region_contains_offset _ extent _ (by have := i.isLt; omega)⟩

def exponentAt (s : CPU) : ExponentWords :=
  .ofNat (readLimbs s.mem (exponentInput s).base).value

theorem exponent_at_word (s : CPU) (i : Fin 4) :
    s.mem.read64 ((exponentInput s).base + BitVec.ofNat 64 (8 * i.val)) = (exponentAt s).word i.val := by
  have word := value_limb (readLimbs s.mem (exponentInput s).base) i.val i.isLt
  fin_cases i <;> simpa [exponentAt, ExponentWords.ofNat, limbAt, Crypto.P256.ModAdd.RISCV64.readLimbs,
    Crypto.P256.ModAdd.RISCV64.wordAt] using word.symm

theorem Invocation.initial_resources {base : Addr} (c : Invocation base) :
    RoundResources base (readyScan c.cpu) (exponentAt c.cpu) := by
  let s := readyScan c.cpu
  have path := c.initialize
  obtain ⟨pc, count, stack, dst, exponent⟩ := c.scan_registers
  have currentStack : s.reg 2#5 = (powerFrame c.cpu).reg 2#5 := stack
  have pointer : exponentArea s = exponentInput c.cpu :=
    congrArg (fun a => (⟨a, 32⟩ : Region)) (exponent.trans (power_frame_reg c.cpu 11#5 (by decide)))
  have stackRange : roundStack s = operandSlots c.cpu := c.round_stack_range
  have inside (p : Addr) (h : (roundStack s).Contains p) := c.operand_contains p (stackRange ▸ h)
  have canRead (p : Addr) (h : c.cpu.mem.canRead p 1 = true) : s.mem.canRead p 1 = true := by
    have preserved := path.keeps_access (.read p .byte) (by rwa [(bit_at_byte c.cpu.mem p).1])
    rwa [(bit_at_byte s.mem p).1] at preserved
  have canWrite (p : Addr) (h : c.cpu.mem.canWrite p 1 = true) : s.mem.canWrite p 1 = true := by
    have preserved := path.keeps_access (.write p .byte) (by rwa [(bit_at_byte c.cpu.mem p).2])
    rwa [(bit_at_byte s.mem p).2] at preserved
  have pool (off : Nat) (fits : off + 8 ≤ 40) :=
    c.memory_word_after_setup (modulusArea base) c.poolExtent c.stackPool off fits
  have memory : RoundMemory base s := by
    refine ⟨?_, currentStack.symm ▸ c.local_stack_aligned,
      fun p h => canRead p (c.stackRead p (inside p h)), fun p h => canWrite p (c.stackWrite p (inside p h)),
      c.poolExtent, c.poolAligned, fun p h => c.stackPool p ⟨inside p h.1, h.2⟩,
      fun p h => canRead p (c.poolRead p h), ?_, ?_, ?_, ?_⟩
    · rw [stackRange]
      exact regionSlice_valid _ 0 176 c.stack_extent (by change 176 ≤ 288; decide)
    · have same := block_read_same (modulusArea base) c.poolExtent (by change 32 ≤ 40; decide)
        (m := s.mem) (n := c.cpu.mem) (fun p h => c.scan_cell p (fun onStack => c.stackPool p ⟨onStack, h⟩))
      exact same.trans c.modulusMatch
    · exact (pool 32 (by decide)).trans c.inverseMatch
    · exact c.setup_values.1.symm ▸ encoded_canonical Fr.one
    · exact c.setup_values.2.symm ▸ encoded_canonical (originalFr c.cpu)
  refine ⟨memory, path.keeps_code c.code, path.keeps_exec (c.code_grants .power), path.keeps_exec (c.code_grants .multiply),
    pointer.symm ▸ c.exponentExtent, pointer.symm ▸ c.exponentAligned,
    fun p h => c.stackExponent p ⟨inside p h.1, pointer ▸ h.2⟩,
    fun p h => canRead p (c.exponentRead p (pointer ▸ h)), ?_⟩
  intro i
  change s.mem.read64 ((exponentArea s).base + _) = _
  rw [pointer]
  exact (c.memory_word_after_setup (exponentInput c.cpu) c.exponentExtent c.stackExponent (8 * i.val)
    (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)).trans (exponent_at_word c.cpu i)

theorem exponent_fits_words (s : CPU) : (exponentAt s).value < 2^256 := by
  unfold exponentAt ExponentWords.ofNat
  have bound := limbs_fit (readLimbs s.mem (exponentInput s).base)
  exact bound

def answer (s : CPU) : Nat := encodeValue (Fr.powNat (originalFr s) (exponentAt s).value)
def afterBody (s : CPU) := bodyOutput (exponentAt s) (readyScan s)
def callerBodyEvents (s : CPU) : List (List Access) := bodyEvents (exponentAt s) (readyScan s)

theorem Invocation.body {base : Addr} (c : Invocation base) :
    BodyResult base (exponentAt c.cpu) (readyScan c.cpu) (afterBody c.cpu) (originalFr c.cpu) :=
  c.initial_resources.body c.scan_registers.1 c.scan_registers.2.1 (exponent_fits_words c.cpu)
    (originalFr c.cpu) c.setup_values.2 c.setup_values.1

end Crypto.Kzg.FrPow.RISCV64
