import Proofs.BlsFpFromBytes.ARMStandardReturn
import Proofs.KzgFrFromDigest.ARMPrepared

namespace Crypto.BlsFpFromBytes.StandardARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister writeWords_word writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open EthLib.Base.ByteOrder (toLE)
open Crypto.Poly1305.ARM64 (run_append)

attribute [local irreducible] reference BlsFpFromBytes.status

def outputEffect {base : Word} (c : Invocation base) (out : State) : Prop :=
  (∀ decoded, reference c.bytes = some decoded →
    (readWords out.mem (outputRegion c.cpu).base).bytes = decoded) ∧
  (reference c.bytes = none →
    ∀ p, (outputRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p)

def Result {base : Word} (c : Invocation base) (out : State) : Prop :=
  out.readReg64 .x0 = BlsFpFromBytes.status c.bytes ∧
  outputEffect c out ∧
  out.pc = c.cpu.readReg64 .lr ∧
  out.status = .Running ∧
  ModeledCPUABI c.cpu out ∧
  (∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p)

private def keepX18 (r : Nat) : Bool := r == 18

private theorem branch_registers (s : State) :
    RegisterFrame keepX18 s (runDecoded [call] s) := by
  change RegisterFrame keepX18 s (Crypto.ChaCha20.ARM64.execute (.bl _) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro i used
  have number : i.toNat = 18 := beq_iff_eq.mp used
  have exactReg : i = 18#5 := BitVec.eq_of_toNat_eq number
  subst i
  exact Crypto.Kzg.FrFromDigest.ARM64.branch_reg s _ _ 18#5 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem registers_after_call {base : Word} (c : Invocation base) :
    RegisterFrame keepX18 c.cpu (called c.cpu) := by
  have entry := decoded_register_frame keepX18 (beforeTest ++ [test]) c.cpu (by decide +kernel)
  have decision : RegisterFrame keepX18 c.cpu (decided c.cpu) :=
    (decided_effect c) ▸ entry
  have setup := decoded_register_frame keepX18 validSetup (decided c.cpu) (by decide +kernel)
  have preparedFrame : RegisterFrame keepX18 (decided c.cpu) (prepared c.cpu) :=
    (prepared_effect c) ▸ setup
  exact (decision.trans preparedFrame).trans (branch_registers (prepared c.cpu))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem multiplied_registers (s : State) : RegisterFrame keepX18 (called s) (multiplied s) :=
  decoded_register_frame _ Crypto.BlsFpMul.ARM64.stagedCode _ (by decide +kernel)

private theorem preserved_registers {base : Word} (c : Invocation base) :
    RegisterFrame keepX18 c.cpu (finished c.cpu) := by
  have entry := registers_after_call c
  have body := multiplied_registers c.cpu
  have epilogue : RegisterFrame keepX18 (multiplied c.cpu) (finished c.cpu) :=
    decoded_register_frame _ (tail 0) _ (by decide +kernel)
  exact (entry.trans body).trans epilogue

private theorem other_saved (i : Fin 13) (notX18 : i.val ≠ 0) :
    ∃ slot : Fin 12, savedRegister slot.val = .gpr (BitVec.ofNat 5 (18 + i.val)) := by
  let index : Nat := if i.val = 11 then 0 else if i.val = 12 then 1 else i.val + 1
  have bounded : index < 12 := by
    unfold index
    split
    · decide
    split
    · decide
    have := i.isLt
    omega
  refine ⟨⟨index, bounded⟩, ?_⟩
  have cap := i.isLt
  by_cases last : i.val = 12
  · simp [index, last, savedRegister, Arm64.Reg.lr]
  by_cases fp : i.val = 11
  · simp [index, fp, savedRegister, Arm64.Reg.x29]
  have positive : i.val + 1 ≠ 0 := by omega
  have above : i.val + 1 ≠ 1 := by omega
  have offset : 17 + (i.val + 1) = 18 + i.val := by omega
  simp only [index, fp, last, if_false, savedRegister, positive, above, offset]

private theorem serial_abi (s out : State) (held : RegisterFrame keepX18 s out)
    (stack : out.sp = s.sp)
    (saved : ∀ i : Fin 12, out.readReg64 (savedRegister i.val) = s.readReg64 (savedRegister i.val)) :
    ModeledCPUABI s out := by
  refine ⟨?_, stack, held.vectors, held.fpsr, held.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases x18 : i.val = 0
  · simpa only [x18] using held.regs 18#5 (by decide)
  · obtain ⟨slot, reg⟩ := other_saved i x18
    rw [← reg]
    exact saved slot

private theorem limbs_written (m : Arm64.Memory) (address : Word) (output : Words) :
    readWords (writeWords m address output) address = output := by
  have limb (i : Fin 6) := writeWords_word m address (nthWord output) 6 i.val i.isLt (by decide)
  have a := limb 0
  have b := limb 1
  have d := limb 2
  have e := limb 3
  have f := limb 4
  have g := limb 5
  simp [nthWord] at a b d e f g
  change Words.mk ((writeWords m address output).read64 address)
    ((writeWords m address output).read64 (address + 8#64))
    ((writeWords m address output).read64 (address + 16#64))
    ((writeWords m address output).read64 (address + 24#64))
    ((writeWords m address output).read64 (address + 32#64))
    ((writeWords m address output).read64 (address + 40#64)) = output
  unfold writeWords
  rw [a, b, d, e, f, g]

theorem serial_accept {base : Word} {c : Invocation base} (valid : c.valid) (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
    (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (value : reference c.bytes = some output.bytes)
    (live : (multiplied c.cpu).status = .Running) (frame : ReturnFrame c) : Result c (finished c.cpu) := by
  refine ⟨frame.success.trans (status_valid _ valid).symm, ?_, frame.link, frame.status.trans live,
    serial_abi _ _ (preserved_registers c) frame.stack frame.saves, ?_⟩
  · constructor
    · intro decoded matched
      have equalBytes := Option.some.inj (value.symm.trans matched)
      rw [frame.memory, memory, limbs_written, equalBytes]
    · intro none
      cases congrArg Option.isSome (value.symm.trans none)
  · intro p _ outside
    have notStack : ¬(stackRegion c.cpu).Contains p := fun inside => outside (.inl inside)
    have notOutput : ¬(outputRegion c.cpu).Contains p := fun inside => outside (.inr inside)
    have notLeaf : ¬(leafFrame c.cpu).Contains p := fun hit => notStack (leaf_inside c p hit)
    rw [frame.memory, memory, writeWords,
      writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p notOutput)]
    unfold Crypto.BlsFpMul.ARM64.frameMemory
    have child : (called c.cpu).sp - 32#64 = (leafFrame c.cpu).base := child_stack ready
    rw [child, writeWords_outside _ _ _ _ _ (caller_outside_delta _ (leaf_valid c) p notLeaf)]
    exact ready.frame p notStack

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem serial_reject {base : Word} (c : Invocation base) (invalid : ¬ c.valid) : Result c (rejection c.cpu) := by
  have frame := reject_effect c
  have entry := decoded_register_frame keepX18 (beforeTest ++ [test]) c.cpu (by decide +kernel)
  have decision : RegisterFrame keepX18 c.cpu (decided c.cpu) := (decided_effect c) ▸ entry
  have preserve : RegisterFrame keepX18 (decided c.cpu) (rejection c.cpu) :=
    decoded_register_frame keepX18 (tail 10) _ (by decide +kernel)
  have rejects := Nat.not_lt.mp invalid
  refine ⟨frame.errorCode.trans (status_invalid _ rejects).symm, ?_, frame.returned, frame.running,
    serial_abi _ _ (decision.trans preserve) frame.stack frame.registers, ?_⟩
  · constructor
    · intro decoded matched
      cases congrArg Option.isSome ((reference_invalid c.bytes rejects).symm.trans matched)
    · intro _
      exact reject_no_output_write c
  · intro p _ outside
    exact frame.keeps p (fun inside => outside (.inl inside))

end Crypto.BlsFpFromBytes.StandardARM64
