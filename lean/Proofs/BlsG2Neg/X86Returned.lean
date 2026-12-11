import Proofs.BlsG2Neg.X86Callee

namespace Crypto.BlsG2Neg.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 savedReg)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp2Neg (negateCoefficients coefficients_reference)
open Crypto.BlsFp2Neg.ARM64 (readCoefficients)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.X86_64 (return_run restored_stack_and_link restored_register restored_live restored_status)
open Crypto.BlsG1Neg (written_cells_outside)

def answerY (s : Cpu) : Coefficients := negateCoefficients
  (readCoefficients (byteView s.mem) (coordinate (source s) 1))

structure Fp2Returned {base : Val} (c : Invocation base) : Prop where
  pc : (afterFp2 c.cpu).rip = resume base
  stack : (afterFp2 c.cpu).regs.get .rsp = X86_64.stack c.cpu - 56#64
  live : (afterFp2 c.cpu).ms = none
  status : (afterFp2 c.cpu).regs.get .rax = 0#64
  words : readCoefficients (byteView (afterFp2 c.cpu).mem) (coordinate (destination c.cpu) 1) = answerY c.cpu
  reference : (answerY c.cpu).values = Crypto.BlsFp2Neg.reference
    (readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) 1)).bytes
  outside : ∀ p, ¬(coordinateRegion (destination c.cpu) 1).Contains p →
    ¬(Crypto.BlsFp2NegStandard.X86_64.scratch (called c.cpu)).Contains p →
    (afterFp2 c.cpu).mem.read p = (called c.cpu).mem.read p

private theorem coefficients_view (s : Cpu) (p : Val) :
    Crypto.BlsFp2NegStandard.X86_64.readCoefficients s p = readCoefficients (byteView s.mem) p := by
  unfold Crypto.BlsFp2NegStandard.X86_64.readCoefficients readCoefficients
  rw [Crypto.BlsFp2NegStandard.X86_64.mem_layout, Crypto.BlsFp2NegStandard.X86_64.mem_layout]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem fp2_returned {base : Val} (c : Invocation base) (r : Ready c) : Fp2Returned c := by
  let input := called c.cpu
  let output := afterFp2 c.cpu
  let inner := r.boundary
  have finish := Crypto.BlsFp2NegStandard.X86_64.serial input inner
  have pc : output.rip = resume base := finish.pc.trans r.link
  have st : output.regs.get .rsp = stack c.cpu - 56#64 := by
    change (Crypto.BlsFp2NegStandard.X86_64.fullRun input).regs.get .rsp = _
    rw [finish.stack, r.stack, BitVec.sub_eq_add_neg, BitVec.add_assoc, BitVec.sub_eq_add_neg]
    rfl
  have factors := Crypto.BlsFp2NegStandard.X86_64.final_words input inner
  have exactWords : readCoefficients (byteView output.mem) (coordinate (destination c.cpu) 1) = answerY c.cpu := by
    rw [coefficients_view] at factors
    unfold Crypto.BlsFp2NegStandard.X86_64.subtracted at factors
    rw [coefficients_view] at factors
    rw [r.sourceRegion, r.destinationRegion] at factors
    change readCoefficients (byteView output.mem) (coordinate (destination c.cpu) 1) =
      negateCoefficients (readCoefficients (byteView (called c.cpu).mem) (coordinate (source c.cpu) 1)) at factors
    rw [← r.source, r.input] at factors
    exact factors
  have inputCanonical :
      (readCoefficients (byteView c.cpu.mem) (coordinate (source c.cpu) 1)).canonical := by
    rw [← r.input]
    exact r.canonical
  refine ⟨pc, st, finish.live, finish.status, exactWords, coefficients_reference _ inputCanonical, ?_⟩
  intro p outside noFrame
  have dstOutside := caller_outside_delta _ inner.dstValid p (by rwa [r.destinationRegion])
  have frameOutside := caller_outside_delta _ inner.scratchValid p noFrame
  have before : output.mem.read p = (Crypto.BlsFp2NegStandard.X86_64.highReturn input).mem.read p := by
    have memory := finish.memory.trans (Crypto.BlsFp2NegStandard.X86_64.upper_effect input inner).memory.symm
    simpa only [Crypto.X86_64.byteView_read] using congrArg (fun m : Arm64.Memory => m.read8 p) memory
  exact before.trans (Crypto.BlsFp2NegStandard.X86_64.outside_scratch_and_output input inner p dstOutside frameOutside)

theorem Fp2Returned.preserves_input_cell {base p : Val} {c : Invocation base}
    (p₀ : Prepared c) (r : Ready c) (f : Fp2Returned c)
    (notPoint : ¬(pointRegion (destination c.cpu)).Contains p)
    (notFrame : ¬(frameRegion c.cpu).Contains p) :
    (byteView (afterFp2 c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  have output (i : Fin 3) : ¬(coordinateRegion (destination c.cpu) i).Contains p :=
    fun h => notPoint (coordinate_inside c.destinationExtent i h)
  have keep := f.outside p (output 1) (fun h => notFrame (r.scratchInside h))
  exact (byte_view_cell _ _ _ keep).trans (call_preserves p₀ r.memory notFrame (output 0) (output 2))

def complete (s : Cpu) : Cpu := execute afterCall (afterFp2 s)

theorem outer_link_unchanged {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : Fp2Returned c) :
    (afterFp2 c.cpu).mem.readSize .q ((afterFp2 c.cpu).regs.get .rsp + 56#64) =
      c.cpu.mem.readSize .q (stack c.cpu) := by
  rw [f.stack, BitVec.sub_add_cancel, byteView_read64, byteView_read64]
  apply read64_eq_of_cells
  intro i
  let location := stack c.cpu + BitVec.ofNat 64 i.val
  have link : (returnRegion c.cpu).Contains location := caller_region_contains_offset _ c.returnExtent _ i.isLt
  have no := c.separation location (.inr (.inr (.inr link)))
  exact f.preserves_input_cell p r (fun h => no (.inl h)) (fun h => no (.inr h))

structure Returned (ready out : Cpu) : Prop where
  status : out.regs.get .rax = ready.regs.get .rax
  stack : out.regs.get .rsp = ready.regs.get .rsp + 64#64
  link : out.rip = ready.mem.readSize .q (ready.regs.get .rsp + 56#64)
  memory : out.mem = ready.mem
  live : out.ms = ready.ms
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) =
    ready.mem.readSize .q (ready.regs.get .rsp + 8#64 + BitVec.ofNat 64 (8 * (5 - i.val)))

theorem finish {base : Val} (c : Invocation base) (p : Prepared c) (r : Ready c) (f : Fp2Returned c) :
    Returned (afterFp2 c.cpu) (complete c.cpu) := by
  let ready := afterFp2 c.cpu
  have canonicalLink : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 56#64)) = true :=
    (outer_link_unchanged c p r f).symm ▸ c.returnCanonical
  have valid : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 8#64 + 48#64)) = true := by
    rw [BitVec.add_assoc]
    exact canonicalLink
  change Returned ready (X86.run (Crypto.HMACSHA256.X86_64.returnCode 8#64 4) ready)
  rw [return_run _ _ _ f.live valid]
  obtain ⟨frame, ip, memory⟩ := restored_stack_and_link ready 8#64 4
  refine ⟨restored_status _ _ _, ?_, ?_, memory, restored_live _ _ _, fun i => restored_register _ _ _ _⟩
  · rw [frame, BitVec.add_assoc]
    rfl
  · rw [ip, BitVec.add_assoc]
    rfl

end Crypto.BlsG2Neg.X86_64
