import Proofs.BlsFpMul.RISCVStandardInvocation
import Proofs.BlsFpMul.EthLibAdapter

namespace Crypto.BlsFpMul.RISCV64.StandardCall

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.BlsFpMul.RISCV64
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.RISCV64 (execute Replay Op align_link)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (nthWord)
open Crypto.Kzg.FrMul.RISCV64 (saveRegs stackRegion save_outside savedMemory)
open EthLib.Base.ByteOrder (ofLE toLE)

def encoded (w : Words) := toLE 48 w.value

def expected (s : CPU) := ethlibBytes (encoded (readLimbs s.mem (leftRegion s).base))
  (encoded (readLimbs s.mem (rightRegion s).base))

def stableRegisters : List Reg := [3, 4, 25, 26, 27]

structure CallResult {base : Addr} (c : Call base) (out : CPU) : Prop where
  output : encoded (readLimbs out.mem (resultRegion c.cpu).base) = expected c.cpu
  status : out.reg 10 = 0
  pc : out.pc = c.cpu.reg 1
  link : out.reg 1 = c.cpu.reg 1
  stack : out.reg 2 = c.cpu.reg 2
  saved : ∀ r ∈ stableRegisters ++ saveRegs, out.reg r = c.cpu.reg r
  frame : ∀ p, (scope base c.cpu).protected p → ¬(stackRegion c.cpu).Contains p →
    ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem decode (w : Words) : ofLE (encoded w) = w.value := by
  rw [encoded, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private theorem serial_reference {base : Addr} (c : Call base) {serial : CPU} {answer : Words}
    (result : SerialResult c.cpu serial answer) : encoded answer = expected c.cpu := by
  have left := load_limbs_outside c.cpu c.regions.stack (leftRegion c.cpu) c.regions.left c.regions.leftSeparate
    (by change 48 ≤ 48; decide)
  have right := load_limbs_outside c.cpu c.regions.stack (rightRegion c.cpu) c.regions.right c.regions.rightSeparate
    (by change 48 ≤ 48; decide)
  change readLimbs (savedMemory c.cpu) (c.cpu.reg 10) = readLimbs c.cpu.mem (c.cpu.reg 10) at left
  change readLimbs (savedMemory c.cpu) (c.cpu.reg 11) = readLimbs c.cpu.mem (c.cpu.reg 11) at right
  have reference := result.refer
  rw [left, right] at reference
  unfold expected
  rw [ethlib_agreement]
  unfold referenceBytes
  simp only [decode]
  exact congrArg (toLE 48) reference

set_option maxRecDepth 22000 in
private theorem retained {base : Addr} (c : Call base) {events : List (List Access)}
    (path : Replay Standard.riscvInstructions base c.cpu stagedCode events (execute stagedCode c.cpu))
    (r : Reg) (keep : r ∈ stableRegisters) : (execute stagedCode c.cpu).reg r = c.cpu.reg r := by
  apply path.keeps_register r
  have checked : ∀ r ∈ stableRegisters, stagedCode.all (fun op => !(op.target == some r)) = true := by decide +kernel
  intro op member
  simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (checked r keep) op member

private theorem result_words {base : Addr} (c : Call base) {final out : CPU} {answer : Words}
    (agree : BorrowAgreement (scope base c.cpu).protected final out) (serial : SerialResult c.cpu final answer) :
    readLimbs out.mem (resultRegion c.cpu).base = answer := by
  have readWord (i : Fin 6) : out.mem.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    have bytes (j : Fin 8) : (scope base c.cpu).protected
        ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
      apply Or.inr
      apply Or.inl
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.regions.result _ (by
        change 8 * i.val + j.val < 48
        have := i.isLt
        have := j.isLt
        omega)
    rw [read64_eq_of_cells _ (fun j => (agree.memory _ (bytes j)).symm), serial.memory, writeLimbs]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := readWord 0
  have b := readWord 1
  have d := readWord 2
  have e := readWord 3
  have f := readWord 4
  have g := readWord 5
  generalize answer = words at a b d e f g ⊢
  cases words
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

theorem call_result_from_agreement {base : Addr} (c : Call base) {out : CPU} {events : List (List Access)}
    (path : Replay Standard.riscvInstructions base c.cpu stagedCode events (execute stagedCode c.cpu))
    (agree : BorrowAgreement (scope base c.cpu).protected (execute stagedCode c.cpu) out) : CallResult c out := by
  let final := execute stagedCode c.cpu
  obtain ⟨answer, value⟩ := serial_effect c.cpu c.inputs
  have oracle : SerialResult c.cpu final answer := value
  have same : final.regs = out.regs := agree.registers
  have registers (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, same]
  have words := result_words c agree oracle
  refine ⟨(congrArg encoded words).trans (serial_reference c oracle),
    (registers _).trans oracle.status, agree.pc.symm.trans (oracle.pc.trans (align_link _ c.linkAlign)),
    (registers _).trans oracle.link, (registers _).trans oracle.stack, ?_, ?_⟩
  · intro r saved
    apply (registers _).trans
    rcases List.mem_append.mp saved with intact | spilled
    · exact retained c path r intact
    · obtain ⟨slot, ht, hr⟩ : ∃ slot ∈ saveRegs.zipIdx, slot.1 = r := by
        have contains : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
        rw [← contains] at spilled
        exact List.mem_map.mp spilled
      rw [← hr]
      exact restore_saved c.cpu final answer c.regions oracle slot ht
  · intro p held offStack offResult
    refine (agree.memory p held).symm.trans ?_
    rw [oracle.memory, writeLimbs]
    refine (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.regions.result p offResult)).trans ?_
    exact save_outside c.cpu c.regions.stack p offStack


abbrev Result {base : Addr} (c : Invocation base) (out : CPU) : Prop :=
  CallResult c.toCall out

theorem result_from_agreement {base : Addr} (c : Invocation base) {out : CPU} {events : List (List Access)}
    (path : Replay Standard.riscvInstructions base c.cpu stagedCode events (execute stagedCode c.cpu))
    (agree : BorrowAgreement (scope base c.cpu).protected (execute stagedCode c.cpu) out) : Result c out :=
  call_result_from_agreement c.toCall path agree

end Crypto.BlsFpMul.RISCV64.StandardCall
