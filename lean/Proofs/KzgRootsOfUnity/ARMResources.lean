import Proofs.KzgRootsOfUnity.ARMInvocation
import Proofs.KzgRootsOfUnity.ARMGrants

set_option autoImplicit false

namespace Crypto.Kzg.RootsOfUnity.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside frame_base_end stackRegion_aligned)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrInverse.ARM64 (SaveGrants)

theorem aligned_mask {p : Word} (aligned : p.toNat % 16 = 0) : p &&& 15#64 = 0#64 := by
  apply BitVec.eq_of_toNat_eq
  change (p &&& 15#64).toNat = 0
  rw [BitVec.toNat_and, show (15#64 : Word).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
  exact aligned

theorem Invocation.save_grants {base : Word} {s : State} {order : Nat} (call : Invocation base s order) :
    SaveGrants s := by
  have align : s.spAligned = true := by
    simp [Arm64.State.spAligned, aligned_mask call.stackAlignment]
  have savedBase : (regionSlice (frameArea s) 224 96).base = s.sp - 96#64 := by rw [saved_area]; rfl
  have savedAlign : (s.sp - 96#64) &&& 15#64 = 0#64 :=
    aligned_mask (stackRegion_aligned _ 96 call.stackAlignment (by decide) (by have := call.enoughStack; omega))
  refine ⟨align, savedAlign, ?_⟩
  intro i
  rw [← savedBase]
  have valid := regionSlice_valid (frameArea s) 224 96 call.frameValid (by change 224 + 96 ≤ 320; decide)
  exact caller_region_write _ _ valid
    (fun p member => call.stackWrite p (regionSlice_inside (frameArea s) 224 96 call.frameValid (by change 224 + 96 ≤ 320; decide) p member))
    _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)

theorem Invocation.path_permissions {base : Word} {s t : State} {order : Nat}
    (call : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t) : ScopedPermissions (scope base s order) t.mem :=
  call.permissions.transport path.keeps_permissions

theorem Invocation.fixed_cell {base : Word} {s t : State} {order : Nat}
    (call : Invocation base s order) {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) s events t)
    {region : Region} (fixed : region ∈ fixedRegions base) (p : Word) (member : region.Contains p) :
    t.mem.cells p = s.mem.cells p := by
  apply fixed_after path
  cases h : writableByte s.mem p
  · rfl
  · have permission := call.permissions.write p h
    rcases permission with stack | dest
    · exact (call.stackFixed region fixed p ⟨stack, member⟩).elim
    · exact (call.outputFixed region fixed p ⟨dest, member⟩).elim

set_option maxRecDepth 8192 in
set_option maxHeartbeats 800000 in
theorem Invocation.prelude_grants {base : Word} {s : State} {order : Nat} (call : Invocation base s order)
    {events : List InstructionObservation} (path : LinkedExecution (imageAt base) s events (enterState s)) :
    PreludeGrants base (enterState s) := by
  have literalMem : exponentPool base ∈ fixedRegions base := by simp [fixedRegions]
  have stackAddress : (enterState s).sp = locals s := enter_state.2.1
  have expBase : (regionSlice (frameArea s) 160 32).base = locals s := by rw [scratch_exponent]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    apply readable_after path
    exact caller_region_read _ _ (call.validFixed _ literalMem) (call.literalRead _ literalMem) _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · intro i
    change (enterState s).mem.read64 _ = _
    have cells := call.fixed_cell path literalMem
    have equal := Crypto.HMACSHA256.ARM64.read64_eq_of_cells (m := (enterState s).mem) (n := s.mem)
      (exponentAddress base + BitVec.ofNat 64 (8 * i.val)) (fun j => by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact cells _ (Crypto.ARM64.Imported.caller_region_contains_offset _ (call.validFixed _ literalMem) _
          (by change 8 * i.val + j.val < 32; have := i.isLt; have := j.isLt; omega)))
    exact equal.trans (call.exponentBytes i)
  · intro i
    rw [writable_after path, stackAddress, ← expBase]
    have fits : 160 + 32 ≤ (frameArea s).bytes := by change 160 + 32 ≤ 320; decide
    exact caller_region_write _ _ (regionSlice_valid _ _ _ call.frameValid fits)
      (fun p member => call.stackWrite p (regionSlice_inside _ _ _ call.frameValid fits _ member)) _ _
      (by change 8 * i.val + 8 ≤ 32; have := i.isLt; omega)
  · have spNat : (locals s).toNat % 16 = 0 := by
      exact stackRegion_aligned _ 160 call.stackAlignment (by decide) (by have := call.enoughStack; omega)
    simp [Arm64.State.spAligned, stackAddress, aligned_mask spNat]

end Crypto.Kzg.RootsOfUnity.ARM64
