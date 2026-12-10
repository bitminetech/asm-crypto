import Proofs.KzgFrCanonical.ARMResult
import Proofs.BlsFpCanonical.ARMStandardReturn

namespace Crypto.BlsFpCanonical.ARM64.StandardCall

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister writeWords_word writeWords_outside)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord writeWords)
open Crypto.Kzg.FrCanonical.ARM64 (other_saved)

abbrev encode (w : Words) := w.bytes

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  bytes : encode (readWords out.mem (outputRegion c.cpu).base) =
    referenceBytes (encode (readWords c.cpu.mem (inputRegion c.cpu).base))
  statusCode : out.readReg64 .x0 = 0
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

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
  exact branch_reg s _ _ 18#5 (by decide)

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem registers_after_call {base : Word} (c : Invocation base) :
    RegisterFrame keepX18 c.cpu (called c.cpu) := by
  have entry := decoded_register_frame keepX18 beforeCall c.cpu (by decide +kernel)
  have prepared : RegisterFrame keepX18 c.cpu (entered c.cpu) :=
    (entry_effect c.cpu c.entryGrants) ▸ entry
  exact prepared.trans (branch_registers (entered c.cpu))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 8000000 in
private theorem multiplied_registers (s : State) : RegisterFrame keepX18 (called s) (multiplied s) :=
  decoded_register_frame _ Crypto.BlsFpMul.ARM64.stagedCode _ (by decide +kernel)

private theorem preserved_registers {base : Word} (c : Invocation base) :
    RegisterFrame keepX18 c.cpu (finished c.cpu) := by
  have entry := registers_after_call c
  have body := multiplied_registers c.cpu
  have tail : RegisterFrame keepX18 (multiplied c.cpu) (finished c.cpu) :=
    decoded_register_frame _ afterCall _ (by decide +kernel)
  exact (entry.trans body).trans tail

private theorem serial_abi {base : Word} {c : Invocation base} (frame : ReturnFrame c) :
    ModeledCPUABI c.cpu (finished c.cpu) := by
  have held := preserved_registers c
  refine ⟨?_, frame.stack, held.vectors, held.fpsr, held.threadPointer⟩
  funext i
  unfold nonvolatile
  by_cases x18 : i.val = 0
  · simpa only [x18] using held.regs 18#5 (by decide)
  · obtain ⟨slot, reg⟩ := other_saved i x18
    rw [← reg]
    exact frame.saves slot

theorem limbs_written (m : Arm64.Memory) (address : Word) (output : Words) :
    readWords (writeWords m address output) address = output := by
  have limb (i : Fin 6) := writeWords_word m address (nthWord output) 6 i.val i.isLt (by decide)
  cases output
  simp [readWords, writeWords, nthWord] at limb ⊢
  exact ⟨by simpa using limb 0, limb 1, limb 2, limb 3, limb 4, limb 5⟩

theorem serial_result {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeWords
      (Crypto.BlsFpMul.ARM64.frameMemory (called c.cpu)) (outputRegion c.cpu).base output)
    (value : encode output = referenceBytes (encode (readWords c.cpu.mem (inputRegion c.cpu).base)))
    (live : (multiplied c.cpu).status = .Running) (frame : ReturnFrame c) : Result c (finished c.cpu) := by
  refine ⟨?_, ?_, frame.link, frame.status.trans live, serial_abi frame, ?_⟩
  · rw [frame.memory, memory, limbs_written]
    exact value
  · have kept := decoded_register_frame (fun r => r == 0) afterCall (multiplied c.cpu) (by decide +kernel)
    exact (kept.regs 0#5 (by decide)).trans ready.multiply_status
  · intro p _ outside
    have notStack : ¬(stackRegion c.cpu).Contains p := fun inside => outside (.inl inside)
    have notOutput : ¬(outputRegion c.cpu).Contains p := fun inside => outside (.inr inside)
    rw [frame.memory, memory, writeWords, writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p notOutput)]
    have outsideLeaf : ¬(leafFrame c.cpu).Contains p := fun hit => notStack (leaf_inside c p hit)
    have childBase : (called c.cpu).sp - 32#64 = (leafFrame c.cpu).base := child_stack ready
    unfold Crypto.BlsFpMul.ARM64.frameMemory
    rw [childBase, writeWords_outside _ _ _ _ _ (caller_outside_delta _ (leaf_valid c) p outsideLeaf)]
    exact ready.frame p notStack

end Crypto.BlsFpCanonical.ARM64.StandardCall
