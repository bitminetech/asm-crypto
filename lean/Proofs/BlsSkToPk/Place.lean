import Proofs.BlsSkToPk.Memory
import Proofs.P256PointLoad.WordMemory

namespace Crypto.BlsSkToPk

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint copyWords copied_outside)
open Crypto.BlsG1Double (readPoint pointValue pointRegion coordinates decode)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PointLoad (read_limbs_on)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000

def locals (sp : Word) : Region := ⟨sp,320⟩

structure Placement (sp xy one : Word) : Prop where
  valid : (locals sp).Valid
  generator : (⟨xy,96⟩ : Region).Valid
  oneValid : (⟨one,48⟩ : Region).Valid
  awayGenerator : (locals sp).Disjoint ⟨xy,96⟩
  awayOne : (locals sp).Disjoint ⟨one,48⟩

variable {sp xy one : Word}

theorem Placement.part (c : Placement sp xy one) (off n : Nat) (h : off + n ≤ 320) (pos : 0 < n) :
    (⟨sp + BitVec.ofNat 64 off,n⟩ : Region).Valid ∧
    (∀ p, (⟨sp + BitVec.ofNat 64 off,n⟩ : Region).Contains p → (locals sp).Contains p) :=
  ⟨slice_valid _ _ _ c.valid h pos,slice_inside _ _ _ c.valid h pos⟩

theorem Placement.point (c : Placement sp xy one) (m : Arm64.Memory) (lit : Literals m xy one) :
    pointValue (install m (sp + 32#64) xy one) (sp + 32#64) = coordinates Crypto.BlsSkToPk.generator := by
  have h := c.part 32 144 (by decide) (by decide)
  exact installed h.1 c.oneValid (fun p hp => c.awayOne p ⟨h.2 p hp.1,hp.2⟩) lit

theorem Placement.frame (c : Placement sp xy one) (m : Arm64.Memory) (p : Word)
    (away : ¬ (pointRegion (sp + 32#64)).Contains p) :
    (install m (sp + 32#64) xy one).cells p = m.cells p := by
  have point : (pointRegion (sp + 32#64)).Valid := (c.part 32 144 (by decide) (by decide)).1
  apply Eq.trans (copied_outside (copyWords m (sp + 32#64) xy 12) _ one 6 (slice_valid _ 96 48 point (by change _ ≤ 144; decide)
    (by decide)) p (fun hit => away (slice_inside _ 96 48 point (by change _ ≤ 144; decide)
      (by decide) p hit)))
  apply copied_outside m (sp + 32#64) xy 12 (c.part 32 96 (by decide) (by decide)).1
  intro hit
  apply away
  refine ⟨hit.1,?_⟩
  change p.toNat < (sp + 32#64).toNat + 144
  change _ ∧ p.toNat < (sp + 32#64).toNat + 96 at hit
  omega

theorem Placement.scalar (c : Placement sp xy one) (m : Arm64.Memory) :
    readLimbs (install m (sp + 32#64) xy one) sp = readLimbs m sp := by
  have same : ∀ p, (slice (locals sp) 0 32).Contains p →
      (install m (sp + 32#64) xy one).cells p = m.cells p := by
    intro p hp
    apply c.frame
    exact fun hit => slices_disjoint _ 0 32 32 144 c.valid (by decide)
      (by change _ ≤ 320; decide) (by decide) (by decide) p ⟨hp,hit⟩
  have v := slice_valid _ 0 32 c.valid (by change _ ≤ 320; decide) (by decide)
  simpa only [slice,locals,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
    read_limbs_on v same 0 (by change _ ≤ 32; decide)

end Crypto.BlsSkToPk
