import Proofs.Ed25519ScalarMul.RISCV64AmbientInvocation
import Proofs.Ed25519ScalarMul.RISCV64Grants

namespace Crypto.Ed25519.ScalarMul.RISCV64.Standard

variable [layout : ModulusLayout]

open Crypto.Ed25519.ScalarMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.Ed25519.ScalarMulImage.RISCV64 (instructions)
open Crypto.P256.ModMul (referenceBytes)
open Crypto.P256.ModMul.RISCV64 (stackRegion leftRegion rightRegion resultRegion constantRegion
  savedStack savedMemory saveRegs initialModulus initialLeft initialRight SerialResult computed_output
  load_limbs_outside restore_saved save_outside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.RISCV64 (execute Replay Op align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open EthLib.Base.ByteOrder (ofLE toLE)

def encoded (w : Words) := toLE 32 w.value

def expected (s : CPU) := referenceBytes (encoded (readLimbs s.mem (constantRegion (reordered s)).base))
  (encoded (readLimbs s.mem (leftRegion (reordered s)).base))
  (encoded (readLimbs s.mem (rightRegion (reordered s)).base))

def stableRegisters : List Reg := [3, 4, 20, 21, 22, 23, 24, 25, 26, 27]

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  output : encoded (readLimbs out.mem (resultRegion (reordered c.cpu)).base) = expected c.cpu
  pc : out.pc = c.cpu.reg 1
  link : out.reg 1 = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  returnCode : out.reg 10 = 0
  saved : ∀ r ∈ stableRegisters ++ saveRegs, out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(stackRegion (reordered c.cpu)).Contains p →
    ¬(resultRegion (reordered c.cpu)).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem decode (w : Words) : ofLE (encoded w) = w.value := by
  rw [encoded, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private theorem serial_reference {base : Addr} (c : Invocation base) {serial : CPU} {answer : Words}
    (result : SerialResult (reordered c.cpu) serial answer) : encoded answer = expected c.cpu := by
  have left := load_limbs_outside (reordered c.cpu) c.regions.stack (leftRegion (reordered c.cpu)) c.regions.left c.regions.leftSeparate
    (by change 32 ≤ 32; decide)
  have right := load_limbs_outside (reordered c.cpu) c.regions.stack (rightRegion (reordered c.cpu)) c.regions.right c.regions.rightSeparate
    (by change 32 ≤ 32; decide)
  have table := load_limbs_outside (reordered c.cpu) c.regions.stack (constantRegion (reordered c.cpu)) c.regions.constants
    c.regions.constantsSeparate (by change 32 ≤ 40; decide)
  change readLimbs (savedMemory (reordered c.cpu)) ((reordered c.cpu).reg 11) = _ at left
  change readLimbs (savedMemory (reordered c.cpu)) ((reordered c.cpu).reg 12) = _ at right
  change readLimbs (savedMemory (reordered c.cpu)) ((reordered c.cpu).reg 13) = _ at table
  simpa only [encoded, expected, initialModulus, initialLeft, initialRight, left, right, table,
    constantRegion, leftRegion, rightRegion, reorder_memory] using result.functional

private theorem retained {base : Addr} (c : Invocation base) {events : List (List Access)}
    (path : Replay instructions base c.cpu program events (execute program c.cpu))
    (r : Reg) (keep : r ∈ stableRegisters) : (execute program c.cpu).reg r = c.cpu.reg r := by
  apply path.keeps_register r
  have checked : ∀ r ∈ stableRegisters, program.all (fun op => !(op.target == some r)) = true := by decide +kernel
  intro op member
  simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (checked r keep) op member

private theorem result_words {base : Addr} (c : Invocation base) {final out : CPU} {answer : Words}
    (agree : BorrowAgreement (scope base c.cpu).protected final out) (serial : SerialResult (reordered c.cpu) final answer) :
    readLimbs out.mem (resultRegion (reordered c.cpu)).base = answer := by
  have readWord (i : Fin 4) : out.mem.read64 ((resultRegion (reordered c.cpu)).base + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    have bytes (j : Fin 8) : (scope base c.cpu).protected
        ((resultRegion (reordered c.cpu)).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.regions.result _ (by
        change 8 * i.val + j.val < 32
        have := i.isLt
        have := j.isLt
        omega)
    rw [read64_eq_of_cells _ (fun j => (agree.memory _ (bytes j)).symm), serial.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := readWord 0
  have b := readWord 1
  have d := readWord 2
  have e := readWord 3
  generalize answer = words at a b d e ⊢
  cases words
  simp [readLimbs, wordAt] at a b d e ⊢
  exact ⟨a, b, d, e⟩

private theorem reboundResult {s out : CPU} {answer : Words}
    (serial : SerialResult s out answer) : SerialResult s (out.put 10 0) answer := by
  refine ⟨serial.memory, serial.pc, ?_, ?_, ?_, serial.functional⟩
  · simpa (config := {decide := true}) using serial.stack
  · simpa (config := {decide := true}) using serial.link
  · intro slot member
    have reg : slot.1 ≠ 10 := by
      have checked : ∀ p ∈ saveRegs.zipIdx, p.1 ≠ 10 := by decide +kernel
      exact checked slot member
    have nonzero : slot.1 ≠ 0 := by
      have checked : ∀ p ∈ saveRegs.zipIdx, p.1 ≠ 0 := by decide +kernel
      exact checked slot member
    simpa only [Crypto.RISCV64.reg_put, Crypto.RISCV64.memory_put, reg, nonzero, if_false] using serial.restored slot member

private theorem reboundSaved (s : CPU) (slot : Reg × Nat) (member : slot ∈ saveRegs.zipIdx) :
    (reordered s).reg slot.1 = s.reg slot.1 := by
  have checked : ∀ p ∈ saveRegs.zipIdx, p.1 = 8 ∨ p.1 = 9 ∨ p.1 = 18 ∨ p.1 = 19 := by decide +kernel
  rcases checked slot member with h | h | h | h <;> rw [h, reorder_effect] <;> rfl

private theorem status_zero (s : CPU) : (s.put 10 0).reg 10 = 0 := by
  rw [Crypto.RISCV64.reg_put]
  simp only [show (10 : Reg) ≠ 0 from by decide, if_false, if_true]

theorem result_from_agreement {base : Addr} (c : Invocation base) {out : CPU} {events : List (List Access)}
    (path : Replay instructions base c.cpu program events (execute program c.cpu))
    (agree : BorrowAgreement (scope base c.cpu).protected (execute program c.cpu) out) : Result c out := by
  let final := execute program c.cpu
  obtain ⟨answer, value⟩ := computed_output (reordered c.cpu) c.inputs
  have oracle : SerialResult (reordered c.cpu) final answer := by
    change SerialResult (reordered c.cpu) (execute program c.cpu) answer
    rw [execute_eq]
    exact reboundResult value
  have link : (reordered c.cpu).reg 1 = c.cpu.reg 1 := by rw [reorder_effect]; rfl
  have stack : (reordered c.cpu).reg 2 = c.cpu.reg 2 := by rw [reorder_effect]; rfl
  have ok : final.reg 10 = 0 := by
    change (execute program c.cpu).reg 10 = 0
    rw [execute_eq]
    exact status_zero _
  have same : final.regs = out.regs := agree.registers
  have registers (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, same]
  have words := result_words c agree oracle
  refine ⟨(congrArg encoded words).trans (serial_reference c oracle),
    agree.pc.symm.trans (oracle.pc.trans (by rw [link]; exact align_link _ c.linkAlign)),
    (registers _).trans (oracle.link.trans link), (registers _).trans (oracle.stack.trans stack),
    (registers _).trans ok, ?_, ?_⟩
  · intro r saved
    apply (registers _).trans
    rcases List.mem_append.mp saved with intact | spilled
    · exact retained c path r intact
    · obtain ⟨slot, ht, hr⟩ : ∃ slot ∈ saveRegs.zipIdx, slot.1 = r := by
        have contains : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
        rw [← contains] at spilled
        exact List.mem_map.mp spilled
      rw [← hr]
      exact (restore_saved (reordered c.cpu) final answer c.regions oracle slot ht).trans (reboundSaved _ _ ht)
  · intro p held offStack offResult
    refine (agree.memory p held).symm.trans ?_
    rw [oracle.memory, writeLimbs]
    refine (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.regions.result p offResult)).trans ?_
    simpa only [reorder_memory] using save_outside (reordered c.cpu) c.regions.stack p offStack

end Crypto.Ed25519.ScalarMul.RISCV64.Standard
