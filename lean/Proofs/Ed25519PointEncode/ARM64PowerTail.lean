import Proofs.Ed25519PointEncode.ARM64MultiplyCall
import Proofs.Ed25519PointEncode.ARM64Schedule
import Proofs.BlsFp2SignBit.ARMStandardBorrow

namespace Crypto.Ed25519.PointEncode.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.BlsFp2SignBit.ARM64.StandardCall (stationary stationary_serial)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem powerTail_from {base : Word} (c : Invocation base) {out : State}
    {seen : List InstructionObservation}
    (run : LinkedSchedule (Crypto.Ed25519.FePow.ARM64.imageAt (powerRegion base).base)
      (stationary (borrow base c.cpu)) 0 (powerEntry c.cpu) seen out)
    (result : Crypto.Ed25519.FePow.ARM64.ScheduledResult (childPower c) out)
    (unchanged : ∀ p, (borrow base c.cpu).protected p →
      ¬(Crypto.Ed25519.FePow.ARM64.borrow (powerRegion base).base (powerEntry c.cpu)).exclusive p →
      out.mem.cells p = (powerEntry c.cpu).mem.cells p) :
    FieldTail c out .multiplyX ∧
      (∀ p, (borrow base c.cpu).protected p → ¬(stackRegion c.cpu).Contains p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      SameCellsOn (saveRegion c.cpu).Contains out.mem (powerEntry c.cpu).mem := by
  have effects := powerEntry_arguments c
  have preserves (p : Word) (held : (borrow base c.cpu).protected p)
      (outside : ¬(stackRegion c.cpu).Contains p) :
      out.mem.cells p = c.cpu.mem.cells p := by
    apply (unchanged p held ?_).trans (powerEntry_preserves_outside c p outside)
    change ¬((Crypto.Ed25519.FePow.ARM64.stackArea (powerEntry c.cpu)).Contains p ∨
      (Crypto.Ed25519.FePow.ARM64.outputArea (powerEntry c.cpu)).Contains p)
    rw [stackSlice c, outputSlice c]
    exact fun h => h.elim
      (fun first => outside (slice_inside c.stackValid (by decide : 0 + 256 ≤ 448) (by decide) p first))
      (fun second => outside (slice_inside c.stackValid (by decide : 256 + 32 ≤ 448) (by decide) p second))
  have saves : SameCellsOn (saveRegion c.cpu).Contains out.mem (powerEntry c.cpu).mem := by
    intro p inSave
    have stack := slice_inside c.stackValid (by decide : 352 + 96 ≤ 448) (by decide) p inSave
    apply unchanged p (.inr (.inl stack))
    change ¬((Crypto.Ed25519.FePow.ARM64.stackArea (powerEntry c.cpu)).Contains p ∨
      (Crypto.Ed25519.FePow.ARM64.outputArea (powerEntry c.cpu)).Contains p)
    rw [stackSlice c, outputSlice c]
    intro hit
    have beforeSave {off size : Nat} (fits : off + size ≤ 448)
        (positive : 0 < size) (earlier : off + size ≤ 352)
        (inside : (slice (stackRegion c.cpu) off size).Contains p) : False := by
      have a := inside
      have b := inSave
      unfold saveRegion Region.Contains at b
      unfold Region.Contains at a
      rw [slice_base c.stackValid fits positive] at a
      rw [slice_base c.stackValid (by decide : 352 + 96 ≤ 448) (by decide)] at b
      change _ ∧ p.toNat < (stackRegion c.cpu).base.toNat + off + size at a
      change (stackRegion c.cpu).base.toNat + 352 ≤ p.toNat ∧ _ at b
      omega
    exact hit.elim (beforeSave (by decide : 0 + 256 ≤ 448) (by decide) (by decide))
      (beforeSave (by decide : 256 + 32 ≤ 448) (by decide) (by decide))
  have loaded {program : Program} {r : Region} (fits : r.Valid)
      (start : program.base = r.base) (count : program.code.length = r.bytes)
      (contained : ∀ p, r.Contains p → readFootprint base c.cpu p)
      (original : program.CodeLoaded c.cpu.mem) : program.CodeLoaded out.mem := by
    apply codeLoaded_of_cells original
    intro i hi
    rw [start]
    have member := contained _ (caller_region_contains_offset r fits i (count ▸ hi))
    exact preserves _ (.inl member) (fun h => c.stackShared _ h member)
  have savedSP : out.sp = c.cpu.sp - 192#64 := result.abi.stack.trans effects.stack
  have aligned : out.sp &&& 15#64 = 0#64 := by
    rw [savedSP]
    exact stackAlignment _ (beq_iff_eq.mp c.stackAligned)
  have aligned8 : out.sp.toNat % 8 = 0 := by
    have bits := congrArg BitVec.toNat aligned
    rw [BitVec.toNat_and] at bits
    change out.sp.toNat &&& (2 ^ 4 - 1) = 0 at bits
    rw [Nat.and_two_pow_sub_one_eq_mod] at bits
    omega
  have access (p : Word) (held : (borrow base c.cpu).protected p) :=
    schedulePreservesAccess run p held
  refine ⟨?_, preserves, saves⟩
  refine {
    pc := by rw [result.returns, show (childPower c).cpu = powerEntry c.cpu from rfl, effects.link, c.entry]; rfl
    live := result.active
    stack := savedSP
    stackAligned := beq_iff_eq.mpr aligned
    localsAligned := aligned8
    platform := platformCompose (powerEntryPlatform c.cpu) (platformFromABI result.abi)
    point := (result.abi.x18_to_x30 ⟨20, by decide⟩ (by decide)).trans effects.point
    destination := (result.abi.x18_to_x30 ⟨19, by decide⟩ (by decide)).trans effects.destination
    encoder := loaded c.encoderFits rfl rfl (fun _ h => .inl h) c.encoder
    multiplier := loaded c.multiplierFits rfl rfl (fun _ h => .inr (.inr (.inl h))) c.multiplier
    freeze := loaded c.freezeFits rfl rfl (fun _ h => .inr (.inr (.inr (.inl h)))) c.freeze
    stackRead := fun p h => (access p (.inr (.inl h))).1 (callRead c (c.stackRead p h))
    stackWrite := fun p h => (access p (.inr (.inl h))).2.trans (callWrite c (c.stackWrite p h))
    pointRead := fun p h => (access p (.inl (.inr (.inr (.inr (.inr (.inr h))))))).1 (callRead c (c.inputRead p h))
    outputWrite := fun p h => (access p (.inr (.inr h))).2.trans (callWrite c (c.outputWrite p h))
  }

theorem powerTail {base : Word} (c : Invocation base) :
    ∃ out seen, LinkedExecution (Crypto.Ed25519.FePow.ARM64.imageAt (powerRegion base).base)
      (powerEntry c.cpu) seen out ∧ seen.length ≤ Crypto.Ed25519.FePow.ARM64.instructionBound ∧
      Crypto.Ed25519.FePow.ARM64.ScheduledResult (childPower c) out ∧
      FieldTail c out .multiplyX ∧
      (∀ p, (borrow base c.cpu).protected p → ¬(stackRegion c.cpu).Contains p →
        out.mem.cells p = c.cpu.mem.cells p) ∧
      SameCellsOn (saveRegion c.cpu).Contains out.mem (powerEntry c.cpu).mem ∧
      ∀ e ∈ seen, CallAccess (borrow base c.cpu) (observedAccessEvent e) := by
  obtain ⟨out, seen, run, bound, result, unchanged, owned⟩ :=
    runEncoderPower c (stationary (borrow base c.cpu)) 0
  obtain ⟨tail, original, saved⟩ := powerTail_from c run result unchanged
  exact ⟨out, seen, stationary_serial run result.active, bound, result, tail, original, saved, owned⟩

end Crypto.Ed25519.PointEncode.ARM64
