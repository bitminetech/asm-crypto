import Proofs.KzgFrCanonical.ARMReturn

namespace Crypto.Kzg.FrCanonical.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells savedRegister writeWords_word writeWords_outside)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.ARM64 (readLimbs wordAt writeLimbs)
open EthLib.Base.ByteOrder (toLE)

abbrev encode (w : Words) := toLE 32 w.value

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  returnStatus : out.readReg64 .x0 = 0
  bytes : encode (readLimbs out.mem (outputRegion c.cpu).base) =
    referenceBytes (encode (readLimbs c.cpu.mem (inputRegion c.cpu).base))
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
  decoded_register_frame _ Crypto.Kzg.FrMul.ARM64.code _ (by decide +kernel)

private theorem preserved_registers {base : Word} (c : Invocation base) :
    RegisterFrame keepX18 c.cpu (finished c.cpu) := by
  have entry := registers_after_call c
  have body := multiplied_registers c.cpu
  have tail : RegisterFrame keepX18 (multiplied c.cpu) (finished c.cpu) :=
    decoded_register_frame _ afterCall _ (by decide +kernel)
  exact (entry.trans body).trans tail

theorem other_saved (i : Fin 13) (notX18 : i.val ≠ 0) :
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
    readLimbs (writeLimbs m address output) address = output := by
  have limb (i : Fin 4) := writeWords_word m address (wordAt output) 4 i.val i.isLt (by decide)
  cases output
  simp [readLimbs, writeLimbs, wordAt] at limb ⊢
  exact ⟨by simpa using limb 0, limb 1, limb 2, limb 3⟩

theorem serial_result {base : Word} {c : Invocation base} (ready : CallReady c) (output : Words)
    (memory : (multiplied c.cpu).mem = writeLimbs (called c.cpu).mem (outputRegion c.cpu).base output)
    (value : encode output = referenceBytes (encode (readLimbs c.cpu.mem (inputRegion c.cpu).base)))
    (live : (multiplied c.cpu).status = .Running) (ok : (multiplied c.cpu).readReg64 .x0 = 0) (frame : ReturnFrame c) : Result c (finished c.cpu) := by
  have keep : RegisterFrame (fun r => r == 0) (multiplied c.cpu) (finished c.cpu) :=
    decoded_register_frame _ afterCall _ (by decide +kernel)
  refine ⟨(keep.regs 0 (by decide)).trans ok, ?_, frame.link, frame.status.trans live, serial_abi frame, ?_⟩
  · rw [frame.memory, memory, limbs_written]
    exact value
  · intro p _ outside
    have notStack : ¬(stackRegion c.cpu).Contains p := fun inside => outside (.inl inside)
    have notOutput : ¬(outputRegion c.cpu).Contains p := fun inside => outside (.inr inside)
    rw [frame.memory, memory, writeLimbs, writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p notOutput)]
    exact ready.frame p notStack

end Crypto.Kzg.FrCanonical.ARM64
