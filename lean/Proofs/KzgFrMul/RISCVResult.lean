import Reference.KzgFrMulEthLib
import Proofs.KzgFrMul.RISCVInvocation

namespace Crypto.Kzg.FrMul.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.Poly1305.RISCV64 (execute Replay Op align_link)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open EthLib.Base.ByteOrder (ofLE toLE)

def encoded (w : Words) := toLE 32 w.value

def expected (s : CPU) := referenceBytes (encoded (readLimbs s.mem (leftRegion s).base))
  (encoded (readLimbs s.mem (rightRegion s).base))

def stableRegisters : List Reg := [3, 4, 8, 25, 26, 27]

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  output : encoded (readLimbs out.mem (resultRegion c.cpu).base) = expected c.cpu
  decoded : FrInverse.decode (encoded (readLimbs out.mem (resultRegion c.cpu).base)) =
    FrInverse.decode (encoded (readLimbs c.cpu.mem (leftRegion c.cpu).base)) *
      FrInverse.decode (encoded (readLimbs c.cpu.mem (rightRegion c.cpu).base))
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

private theorem serial_reference {base : Addr} (c : Invocation base) {serial : CPU} {answer : Words}
    (result : SerialResult c.cpu serial answer) : encoded answer = expected c.cpu := by
  have left := load_limbs_outside c.cpu c.regions.stack (leftRegion c.cpu) c.regions.left c.regions.leftSeparate
    (by change 32 ≤ 32; decide)
  have right := load_limbs_outside c.cpu c.regions.stack (rightRegion c.cpu) c.regions.right c.regions.rightSeparate
    (by change 32 ≤ 32; decide)
  have reference := result.refer
  change answer.value = referenceValue (readLimbs (savedMemory c.cpu) (leftRegion c.cpu).base).value
    (readLimbs (savedMemory c.cpu) (rightRegion c.cpu).base).value at reference
  rw [left, right] at reference
  unfold expected referenceBytes
  simp only [decode]
  exact congrArg (toLE 32) reference

private theorem retained {base : Addr} (c : Invocation base) {events : List (List Access)}
    (path : Replay riscvInstructions base c.cpu program events (execute program c.cpu))
    (r : Reg) (keep : r ∈ stableRegisters) : (execute program c.cpu).reg r = c.cpu.reg r := by
  apply path.keeps_register r
  have checked : ∀ r ∈ stableRegisters, program.all (fun op => !(op.target == some r)) = true := by decide +kernel
  intro op member
  simpa only [Bool.not_eq_true', beq_eq_false_iff_ne] using List.all_eq_true.mp (checked r keep) op member

private theorem result_words {base : Addr} (c : Invocation base) {final out : CPU} {answer : Words}
    (agree : BorrowAgreement (scope base c.cpu).protected final out) (serial : SerialResult c.cpu final answer) :
    readLimbs out.mem (resultRegion c.cpu).base = answer := by
  have readWord (i : Fin 4) : out.mem.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    have bytes (j : Fin 8) : (scope base c.cpu).protected
        ((resultRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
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

theorem result_from_agreement {base : Addr} (c : Invocation base) {out : CPU} {events : List (List Access)}
    (path : Replay riscvInstructions base c.cpu program events (execute program c.cpu))
    (agree : BorrowAgreement (scope base c.cpu).protected (execute program c.cpu) out) : Result c out := by
  let final := execute program c.cpu
  obtain ⟨answer, value⟩ := serial_effect c.cpu c.inputs
  have oracle : SerialResult c.cpu final answer := value
  have same : final.regs = out.regs := agree.registers
  have registers (r : Reg) : out.reg r = final.reg r := by simp only [CPU.reg, same]
  have words := result_words c agree oracle
  have bytes := (congrArg encoded words).trans (serial_reference c oracle)
  refine ⟨bytes, ?_, (registers _).trans oracle.status,
    agree.pc.symm.trans (oracle.pc.trans (align_link _ c.linkAlign)),
    (registers _).trans oracle.link, (registers _).trans oracle.stack, ?_, ?_⟩
  · rw [bytes]
    exact decode_reference _ _
  · intro r saved
    apply (registers _).trans
    rcases List.mem_append.mp saved with intact | spilled
    · exact retained c path r intact
    · by_cases h : r = 8
      · exact retained c path r (by simp [stableRegisters, h])
      obtain ⟨slot, ht, hr⟩ : ∃ slot ∈ saveRegs.zipIdx, slot.1 = r := by
        have contains : saveRegs.zipIdx.map Prod.fst = saveRegs := by decide +kernel
        rw [← contains] at spilled
        exact List.mem_map.mp spilled
      rw [← hr]
      exact restore_saved c.cpu final answer c.regions oracle slot ht (hr ▸ h)
  · intro p held offStack offResult
    refine (agree.memory p held).symm.trans ?_
    rw [oracle.memory, writeLimbs]
    refine (writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.regions.result p offResult)).trans ?_
    exact save_outside c.cpu c.regions.stack p offStack

theorem Result.returnSuffix {base : Addr} {c : Invocation base} {out : CPU} (res : Result c out)
    (i : Fin 2) : out.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
      riscvFetchSuffix[i.val]!.toBitVec := by
  let p := base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)
  have held := c.code_borrowed (byteLength riscvInstructions + i.val) (by
    change byteLength riscvInstructions + i.val < byteLength riscvInstructions + 2
    have := i.isLt
    omega)
  have code : (scope base c.cpu).shared p := by
    exact .inl (caller_region_contains_offset _ c.codeValid _ (by
      change byteLength riscvInstructions + i.val < byteLength riscvInstructions + 2
      have := i.isLt
      omega))
  exact (Crypto.ARM64.Imported.read8_of_cell _ (res.frame p held
    (fun h => c.separated p (.inr h) code) (fun h => c.separated p (.inl h) code))).trans (c.returnSuffix i)

end Crypto.Kzg.FrMul.RISCV64
