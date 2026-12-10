import Proofs.BlsFpToBytes.ARMStandardPath
import Proofs.AES128CTR.ARM64Registers
import Proofs.KzgFrCanonical.ARMResult

namespace Crypto.BlsFpToBytes.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  bytes : (readWords out.mem (outputRegion c.cpu).base).bytes.toList =
    reference (readWords c.cpu.mem (inputRegion c.cpu).base).bytes
  statusCode : out.readReg64 .x0 = 0
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private def keepX18 (r : Nat) : Bool := r == 18

private theorem child_registers {base : Word} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c)) :
    RegisterFrame keepX18 (called c.cpu) (childFinish c) := by
  refine ⟨?_, result.abi.vectors, result.abi.fpsr, result.abi.threadPointer⟩
  intro i used
  have number : i.toNat = 18 := beq_iff_eq.mp used
  have exactReg : i = 18#5 := BitVec.eq_of_toNat_eq number
  subst i
  exact congrFun result.abi.nonvolatile (0 : Fin 13)

private theorem branch_registers (s : State) (next link : Word) :
    RegisterFrame keepX18 s ((s.writeReg64 .lr link).setPC next) := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro i used
  have number : i.toNat = 18 := beq_iff_eq.mp used
  have exactReg : i = 18#5 := BitVec.eq_of_toNat_eq number
  subst i
  exact Crypto.BlsFpCanonical.ARM64.StandardCall.branch_reg s next link 18#5 (by decide)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem serial_abi {base : Word} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (returned : ReturnFacts c) : ModeledCPUABI c.cpu (finished c) := by
  have entry := decoded_register_frame keepX18 beforeCall c.cpu (by decide +kernel)
  have enteredFrame : RegisterFrame keepX18 c.cpu (entered c.cpu) := c.enters ▸ entry
  have branch : RegisterFrame keepX18 (entered c.cpu) (called c.cpu) :=
    (call_effect base c.cpu c.pc).symm ▸ branch_registers _ _ _
  have encoding : RegisterFrame keepX18 (childFinish c) (encoded (childFinish c)) :=
    decoded_register_frame keepX18 encodeCode _ (by decide +kernel)
  have tail : RegisterFrame keepX18 (encoded (childFinish c)) (finished c) :=
    decoded_register_frame keepX18 restore _ (by decide +kernel)
  have held := (((enteredFrame.trans branch).trans (child_registers result)).trans encoding).trans tail
  refine ⟨?_, returned.stack, held.vectors, held.fpsr, held.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases first : i.val = 0
  · simpa only [first] using held.regs 18#5 (by decide)
  · obtain ⟨slot, reg⟩ := Crypto.Kzg.FrCanonical.ARM64.other_saved i first
    rw [← reg]
    exact returned.saves slot

private theorem outside_gap (p first : Word) (offset span : Nat) (fit : offset + span ≤ 320)
    (past : 320 ≤ (p - first).toNat) : span ≤ (p - (first + BitVec.ofNat 64 offset)).toNat := by
  rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le]
  · rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
    omega
  · change (BitVec.ofNat 64 offset).toNat ≤ (p - first).toNat
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : offset < 2 ^ 64)]
    omega

private theorem finished_frame {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (enc : EncodingFacts (childFinish c)) (returned : ReturnFacts c)
    (memory : (childFinish c).mem = nestedMemory c w)
    (p : Word) (except : ¬(scope base c.cpu).exclusive p) : (finished c).mem.cells p = c.cpu.mem.cells p := by
  have stack := caller_outside_delta _ c.stackValid p (fun held => except (.inl held))
  have output := caller_outside_delta _ c.outputValid p (fun held => except (.inr held))
  let start := (stackRegion c.cpu).base
  have separated (off span : Nat) (fit : off + span ≤ 320) :
      span ≤ (p - (start + BitVec.ofNat 64 off)).toNat := outside_gap p start off span fit stack
  have localAddress : locals c.cpu = start + 176#64 := by
    simp only [start, locals, stackRegion, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have childSaved : (called c.cpu).sp - 96#64 = start + 80#64 := by
    rw [c.call_facts.stack, localAddress]
    simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  have resultAddress := (c.child_return result).2.2.2
  rw [returned.memory, enc.memory, resultAddress, Crypto.BlsFpNeg.ARM64.writeWords,
    writeWords_outside _ _ _ _ _ output, memory, nestedMemory,
    Crypto.BlsFpNeg.ARM64.writeWords, localAddress, writeWords_outside _ _ _ _ _ (separated 176 48 (by decide)),
    writeWords_outside _ _ _ _ _ (Nat.le_trans (by decide : 32 ≤ 320) stack),
    writeWords_outside _ _ _ _ _ (separated 32 48 (by decide)), frameMem, childSaved,
    writeWords_outside _ _ _ _ _ (separated 80 96 (by decide))]
  exact c.call_facts.frame _ (fun held => except (.inl held))

private def keepX0 (r : Nat) : Bool := r == 0

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem serial_status {base : Word} {c : Invocation base}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c)) :
    (finished c).readReg64 .x0 = 0 := by
  have enc : RegisterFrame keepX0 (childFinish c) (encoded (childFinish c)) :=
    decoded_register_frame keepX0 encodeCode _ (by decide +kernel)
  have tail : RegisterFrame keepX0 (encoded (childFinish c)) (finished c) :=
    decoded_register_frame keepX0 restore _ (by decide +kernel)
  have held := (enc.trans tail).regs 0#5 (by decide)
  exact held.trans result.statusCode

set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
theorem serial_result {base : Word} {c : Invocation base} {w : Words}
    (result : Crypto.BlsFpCanonical.ARM64.StandardCall.Result c.child (childFinish c))
    (enc : EncodingFacts (childFinish c)) (returned : ReturnFacts c)
    (nested : (childFinish c).mem = nestedMemory c w) : Result c (finished c) := by
  refine ⟨?_, serial_status result, returned.pc, returned.status, serial_abi result returned,
    fun p _ except => finished_frame result enc returned nested p except⟩
  rw [returned.memory, enc.memory, (c.child_return result).2.2.2, Crypto.BlsFpCanonical.ARM64.StandardCall.limbs_written, (c.child_return result).2.1]
  exact c.reference_after_encoding result

end Crypto.BlsFpToBytes.ARM64.StandardCall
