import Proofs.BlsFp6Inverse.ARMNonresidueAccess
import Proofs.BlsFp2MulNr.ARMEqual

namespace Crypto.BlsFp6Inverse.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Mul (reduced nonresidue)
open Crypto.BlsFp6Mul.ARM64 (keepPlatform)
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFp2MulNr.ARM64
  (prepared subtract_effect add_effect copy_effect serial_abi complete result_words copy_outside
    subArgs subEntry sub_registers addArgs addEntry add_registers afterSub afterAdd
    beforeSub beforeAdd afterCopy atCopy field frame_base temporary scratch_slice)
open Crypto.HMACSHA256.ARM64 (savedRegister frameMem writeWords_outside)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

private theorem branch_frame (s : Arm64.State) (delta : Word) :
    RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved s (runDecoded [.bl delta] s) := by
  change RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved s (Crypto.ChaCha20.ARM64.execute (.bl delta) s)
  rw [Crypto.Poly1305.ARM64.call_state]
  refine ⟨?_, rfl, rfl, rfl⟩
  intro r allowed
  have safe : r ≠ 30#5 := by intro e; subst r; contradiction
  simp [Arm64.State.setPC, Arm64.State.writeReg64, Arm64.State.readReg64,
    Arm64.RegFile.read, Arm64.RegFile.write, safe]

set_option maxRecDepth 20000 in
private theorem auxiliary_frame (s : Arm64.State) :
    RegisterFrame (fun n => n == 18) s (complete s) := by
  let keep := fun n : Nat => n == 18
  have restrict (a b : Arm64.State) (f : RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved a b) : RegisterFrame keep a b := by
    refine ⟨?_, f.vectors, f.fpsr, f.threadPointer⟩
    intro r allowed
    have eq : r.toNat = 18 := beq_iff_eq.mp allowed
    apply f.regs
    simp [Crypto.BlsFp2MulNr.ARM64.saved, eq]
  have head : RegisterFrame keep s (subArgs s) :=
    decoded_register_frame _ beforeSub s (by decide +kernel)
  have subJump : RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved (subArgs s) (subEntry s) := branch_frame _ _
  have args : RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved (afterSub s) (addArgs s) :=
    decoded_register_frame _ beforeAdd (afterSub s) (by decide +kernel)
  have addJump : RegisterFrame Crypto.BlsFp2MulNr.ARM64.saved (addArgs s) (addEntry s) := branch_frame _ _
  have tail : RegisterFrame keep (afterAdd s) (complete s) := by
    unfold complete afterCopy atCopy
    rw [← run_append, ← run_append]
    exact decoded_register_frame _ _ _ (by decide +kernel)
  exact (head.trans (restrict _ _ (((subJump.trans (sub_registers _)).trans args).trans
    (addJump.trans (add_registers _))))).trans tail

private theorem nonresidue_frame (s : Arm64.State) (abi : BlsFp2MulNr.ARM64.ABI s) :
    RegisterFrame keepPlatform s (complete s) :=
  register_frame_of_saved (auxiliary_frame s) abi.saved

attribute [local irreducible] runDecoded

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
theorem nonresidue_run {base : Address} (c : Invocation base) {s : State}
    (i : Fin 8) (a : Operand) (ctx : Context base c.cpu s)
    {offset : Nat} (go : Entered base c.cpu s ⟨i, .nonresidue a⟩ offset)
    (readA : a.group ≠ .result) (can : reduced (read (layout c.cpu) s.mem a)) :
    ∃ trace : BlsFp2MulNr.ARM64.Trace,
      BlsFp2MulNr.ARM64.Route (childBase base arm64NonresidueDelta) s trace ∧
      Crypto.BlsFp6Mul.ARM64.NonresidueAccess s ∧
      ChildResult base c.cpu s (complete s) ⟨i, .nonresidue a⟩ (trace.events s) := by
  obtain ⟨b, copying, returning, aligned, writes⟩ := nonresidue_access c i a ctx go readA can
  have pre := prepared s aligned (beq_iff_eq.mp returning.align) writes
  have sub := subtract_effect s b pre
  have add := add_effect s b sub
  have copied := copy_effect s b copying add
  have fin := serial_abi s b returning add copied
  have pc : s.pc = childBase base arm64NonresidueDelta := go.pc
  have loaded : BlsFp2MulNr.ARM64.Loaded s.pc s := by
    constructor
    intro image
    rw [pc]
    exact ctx.loaded (.nonresidue image)
  obtain ⟨trace, execution⟩ := BlsFp2MulNr.ARM64.run s loaded go.live pre sub add fin
  rw [pc] at execution
  let dst := Operand.work i
  have x0 := go.argument0 dst rfl
  have x1 := go.argument1 a rfl
  have kept (p : Address) (outsideChild : ¬(layout c.cpu).child.Contains p)
      (outsideOutput : ¬(dst.region (layout c.cpu)).Contains p) :
      (complete s).mem.cells p = s.mem.cells p := by
    have away (hit : (BlsFp2MulNr.ARM64.stack s).Contains p) : False :=
      outsideChild (child_frame_inside c go.pointers 144 (by decide) (by decide) p hit)
    have temp : ¬(field (temporary s)).Contains p := fun hit =>
      away (slice_inside _ 0 48 b.stackValid (by change 0+48 ≤ 144; decide) (by decide) _
        ((scratch_slice s).symm ▸ hit))
    have out : ¬(BlsFp2MulNr.ARM64.extension (BlsFp2MulNr.ARM64.output s)).Contains p := by
      change ¬(Crypto.BlsFp6Neg.fp2Region (s.readReg64 .x0)).Contains p
      rw [x0]
      exact outsideOutput
    have typed : (Crypto.BlsFp2MulNr.ARM64.frame s).Valid :=
      slice_valid _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide)
    have distance := caller_outside_delta _ typed p (fun hit =>
      away (slice_inside _ 48 96 b.stackValid (by change 48+96 ≤ 144; decide) (by decide) _ hit))
    rw [frame_base] at distance
    rw [fin.memory, copy_outside s b add copied p temp out]
    exact writeWords_outside _ _ _ 12 p distance
  refine ⟨trace, execution, ⟨b, copying, returning, aligned, writes⟩,
    ⟨embed_nonresidue execution.path, ⟨?_, ?_⟩, kept,
      fin.returns, fin.running, fin.sp, nonresidue_frame s fin⟩⟩
  · have value := result_words s b add copied
    change (readFp2 (complete s).mem (dst.address (layout c.cpu))).values = _
    rw [← x0, fin.memory]
    change (BlsFp2MulNr.ARM64.readCoefficients (afterCopy s).mem (BlsFp2MulNr.ARM64.output s)).values = _
    rw [value]
    have numeric := BlsFp2MulNr.coefficients_reference _ b.canonical
    unfold BlsFp2MulNr.reference at numeric
    simp only [BlsFp2Add.Coefficients.bytes, ofLE_words] at numeric
    change _ = nonresidue (read (layout c.cpu) s.mem a)
    rw [read, ← x1]
    exact numeric
  · intro op other
    exact preserves_read (valid_layout c) other.symm kept

end Crypto.BlsFp6Inverse.ARM64
