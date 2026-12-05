import Proofs.KzgFrPow.RISCVInitValues
import Proofs.KzgFrPow.RISCVPublicScan
import Proofs.KzgFrPow.WordLayout
import Proofs.KzgFrInverse.RISCVLoop

set_option autoImplicit false

namespace Crypto.Kzg.FrPow.RISCV64

open Crypto.Baseline
open Crypto.Kzg.FrInverse.RISCV64
open Crypto.Kzg.FrInverse (decodeValue encodeValue encode_decodeValue encode_one one_words_value oneWords encoded_canonical bitsFromHigh appendBit)
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open EthLib.Cryptography.Bls (Fr)

theorem Invocation.operand_contains {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) (p : Addr)
    (h : (operandSlots c.cpu).Contains p) : (totalStack c.cpu).Contains p :=
  regionSlice_inside _ 0 144 c.stack_extent (by change 144 ≤ 256; decide) p h

private theorem bit_at_byte (m : Arm64.Memory) (p : Addr) :
    (Access.read p .byte).permitted m = m.canRead p 1 ∧ (Access.write p .byte).permitted m = m.canWrite p 1 := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one]

theorem Invocation.memory_word_after_setup {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope)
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

attribute [local irreducible] readyScan powerFrame
theorem Invocation.initial_resources {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) :
    RoundResources base (readyScan c.cpu) (exponentAt c.cpu) := by
  let s := readyScan c.cpu
  have path := c.initialize
  obtain ⟨pc, count, stack, dst, exponent⟩ := c.scan_registers
  have currentStack : s.reg 2#5 = (powerFrame c.cpu).reg 2#5 := stack
  have pointer : exponentArea s = exponentInput c.cpu :=
    congrArg (fun a => (⟨a, 32⟩ : Region)) (exponent.trans (power_frame_register c.cpu).2.2)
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
      exact regionSlice_valid _ 0 144 c.stack_extent (by change 144 ≤ 256; decide)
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

def answer (s : CPU) : Nat := encodeValue (Fr.powNat (originalFr s) (exponentAt s).value)
def roundStart (s : CPU) : CPU := scanned (exponentAt s) 256 (readyScan s)
def bodyOutput (s : CPU) : CPU := runRoundsFor (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)
def bodyEvents (s : CPU) : List (List Access) :=
  scanEvents (exponentAt s) 256 (readyScan s) ++ loopEventsFor (exponentAt s) (rounds (exponentAt s).value 256) (roundStart s)

structure BodyResult (base : Addr)  (s : CPU) : Prop where
  trace : LinkedReplay base (readyScan s) (bodyEvents s) (bodyOutput s)
  resources : RoundResources base (bodyOutput s) (exponentAt s)
  frame : RoundFrame (readyScan s) (bodyOutput s)
  pc : (bodyOutput s).pc = powerBase base + 0xb2#64
  stack : (bodyOutput s).reg 2#5 = (originalAccumulator s).base
  destination : (bodyOutput s).reg 9#5 = (resultArea s).base
  value : (readLimbs (bodyOutput s).mem (originalAccumulator s).base).value = answer s

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem Invocation.body {base : Addr} {nativeScope : CPU → Crypto.Baseline.BorrowScope} (c : Invocation base nativeScope) : BodyResult base c.cpu := by
  let s := readyScan c.cpu
  let e := exponentAt c.cpu
  let t := roundStart c.cpu
  let n := rounds e.value 256
  have table := scan_for c.initial_resources c.scan_registers.1 255 (by decide) c.scan_registers.2.1
  have fitted : e.value < 2 ^ 256 := limbs_fit (readLimbs c.cpu.mem (exponentInput c.cpu).base)
  have decoded : (bitsFromHigh e.value n).foldl appendBit 0 = e.value := scanned_bits e.value fitted
  have pc : t.pc = powerBase base + (if n = 0 then 0xb2#64 else 0x80#64) := table.pc
  have held : t.reg 2#5 = (originalAccumulator c.cpu).base := table.frame.stack.trans (c.scan_registers.2.2.1.trans (congrArg Region.base (accumulator_range c)).symm)
  have dst : t.reg 9#5 = (resultArea c.cpu).base := table.frame.output.trans (c.scan_registers.2.2.2.1.trans (power_frame_register c.cpu).1)
  have copy : (readLimbs t.mem (copyAddress t)).value = encodeValue (originalFr c.cpu) := by
    rw [show t.mem = s.mem from table.frame.memory, show copyAddress t = copyAddress s from congrArg (· + 32#64) table.frame.stack]
    exact c.setup_values.2
  have one : (readLimbs t.mem (accumulator t)).value = encodeValue (Fr.powNat (originalFr c.cpu) 0) := by
    rw [show t.mem = s.mem from table.frame.memory, show accumulator t = accumulator s from table.frame.stack,
      Fr.powNat_zero]
    exact c.setup_values.1
  have stable : RoundFrame s t := fun p _ => congrArg (fun m => m.cells p) table.frame.memory
  by_cases zero : n = 0
  · have out : bodyOutput c.cpu = t := by
      change runRoundsFor e n t = _
      rw [zero, runRoundsFor]
    have events : bodyEvents c.cpu = scanEvents e 256 s := by
      change scanEvents e 256 s ++ loopEventsFor e n t = _
      rw [zero, loopEventsFor, List.append_nil]
    have value : (readLimbs t.mem (originalAccumulator c.cpu).base).value = answer c.cpu := by
      have same : 0 = e.value := by rw [zero, bitsFromHigh, List.foldl_nil] at decoded; exact decoded
      change (readLimbs t.mem (originalAccumulator c.cpu).base).value = encodeValue (Fr.powNat (originalFr c.cpu) e.value)
      rw [← held, ← same]
      exact one
    have path : LinkedReplay base s (bodyEvents c.cpu) (bodyOutput c.cpu) := by
      rw [out, events]
      exact table.trace
    refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [out]
    · exact table.resources
    · exact stable
    · rw [pc, if_pos zero]
    · exact held
    · exact dst
    · exact value
  · have sum : n - 1 + 1 = n := by omega
    have bound : n ≤ 256 := rounds_le e.value 256
    have entry : t.pc = powerBase base + 0x80#64 := by rw [pc, if_neg zero]
    have count := table.count (show 0 < n from Nat.pos_of_ne_zero zero)
    have steps := table.resources.loop (n - 1) (by omega) entry count (originalFr c.cpu) 0 copy one
    let out := runRoundsFor e (n - 1 + 1) t
    have output : bodyOutput c.cpu = out := by
      change runRoundsFor e n t = runRoundsFor e (n - 1 + 1) t
      rw [sum]
    have events : bodyEvents c.cpu = scanEvents e 256 s ++ loopEventsFor e (n - 1 + 1) t := by
      change scanEvents e 256 s ++ loopEventsFor e n t = _
      rw [sum]
    have sp : out.reg 2#5 = (originalAccumulator c.cpu).base := steps.stack.trans held
    have value : (readLimbs out.mem (originalAccumulator c.cpu).base).value = answer c.cpu := by
      have numeric := steps.exponent
      have consumed : (bitsFromHigh e.value (n - 1 + 1)).foldl appendBit 0 = e.value := by
        rw [sum]
        exact decoded
      rw [consumed] at numeric
      rw [← sp]
      exact numeric
    have path : LinkedReplay base s (bodyEvents c.cpu) (bodyOutput c.cpu) := by
      rw [output, events]
      exact table.trace.append steps.trace
    refine ⟨path, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [output]
    · exact steps.resources
    · exact stable.trans steps.frame table.frame.stack
    · exact steps.pc
    · exact sp
    · exact steps.destination.trans dst
    · exact value

end Crypto.Kzg.FrPow.RISCV64
