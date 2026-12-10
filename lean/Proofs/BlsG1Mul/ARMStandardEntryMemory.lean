import Proofs.BlsG1Mul.ARMStandardCallable

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)

def entryPoint (s : State) := pointRegion (s.readReg64 .x0)
def entryScalar (s : State) : Region := ⟨s.readReg64 .x1,32⟩
def entryOutput (s : State) := pointRegion (s.readReg64 .x2)

structure EntryMemory (base : Word) (s : State) : Prop where
  stackValid : (outerStack s).Valid
  stackRead : ∀ a, (outerStack s).Contains a → s.mem.canRead a 1 = true
  stackWrite : ∀ a, (outerStack s).Contains a → s.mem.canWrite a 1 = true
  pointValid : (entryPoint s).Valid
  pointAway : (outerStack s).Disjoint (entryPoint s)
  pointRead : ∀ a, (entryPoint s).Contains a → s.mem.canRead a 1 = true
  scalarValid : (entryScalar s).Valid
  scalarAway : (outerStack s).Disjoint (entryScalar s)
  scalarRead : ∀ a, (entryScalar s).Contains a → s.mem.canRead a 1 = true
  outputValid : (entryOutput s).Valid
  outputAway : (outerStack s).Disjoint (entryOutput s)
  outputPointAway : (entryOutput s).Disjoint (entryPoint s)
  outputScalarAway : (entryOutput s).Disjoint (entryScalar s)
  outputWrite : ∀ a, (entryOutput s).Contains a → s.mem.canWrite a 1 = true
  outputAligned : (s.readReg64 .x2).toNat % 8 = 0
  outputPool : ∀ op, (entryOutput s).Disjoint (BlsG1Add.Standard.ARM64.constantPool (addBase base) op)
  outputOne : (entryOutput s).Disjoint (BlsG1Add.Standard.ARM64.onePool (addBase base))
  outputCode : ∀ image, (entryOutput s).Disjoint (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image)

theorem entry_workspace {base : Word} {s : State} (mem : EntryMemory base s)
    (aligned : s.spAligned = true) (cap : Capture s (captured s))
    (path : LinkedExecution base s (Crypto.HMACSHA256.ARM64.decodedEvents capture s) (captured s)) :
    Workspace (captured s) ∧ SelectionResources (captured s) ∧ OutputResources base (captured s) := by
  let t := captured s
  have slice : activeStack t = Crypto.BlsFp12Conjugate.slice (outerStack s) 0 1856 :=
    captured_active_slice s t cap.stack
  have inside (a : Word) (hit : (activeStack t).Contains a) : (outerStack s).Contains a := by
    rw [slice] at hit
    exact slice_inside _ _ _ mem.stackValid (by change _ ≤ 1952; decide) (by decide) a hit
  have valid : (activeStack t).Valid := by
    rw [slice]; exact slice_valid _ _ _ mem.stackValid (by change _ ≤ 1952; decide) (by decide)
  have point : sourceRegion t = entryPoint s := by
    change pointRegion (t.readReg64 .x20) = _
    rw [show t.readReg64 .x20 = s.readReg64 .x0 from cap.point]; rfl
  have scalar : scalarRegion t = entryScalar s := by
    change (⟨t.readReg64 .x22,32⟩ : Region) = _
    rw [show t.readReg64 .x22 = s.readReg64 .x1 from cap.scalar]; rfl
  have output : outputRegion t = entryOutput s := by
    change pointRegion (t.readReg64 .x19) = _
    rw [show t.readReg64 .x19 = s.readReg64 .x2 from cap.result]; rfl
  have spAligned : t.spAligned = true := by
    change ((t.sp &&& 15#64) == 0#64) = true
    rw [cap.stack]
    exact beq_iff_eq.mpr (BlsG1Double.ARM64.aligned_sub _ _ (beq_iff_eq.mp aligned) (by decide))
  have align8 : t.sp.toNat % 8 = 0 := by
    have mask : t.sp &&& 15#64 = 0#64 := beq_iff_eq.mp spAligned
    have value := congrArg BitVec.toNat mask
    rw [BitVec.toNat_and] at value
    change t.sp.toNat &&& (2^4-1) = 0 at value
    rw [Nat.and_two_pow_sub_one_eq_mod] at value
    exact Nat.dvd_iff_mod_eq_zero.mp (dvd_trans (by decide : 8 ∣ 16) (Nat.dvd_iff_mod_eq_zero.mpr value))
  refine ⟨⟨valid,fun a h => path.keeps_read a 1 (mem.stackRead a (inside a h)),
      fun a h => by rw [path.keeps_write a 1]; exact mem.stackWrite a (inside a h),spAligned,align8⟩, ?_, ?_⟩
  · refine ⟨point ▸ mem.pointValid, ?_, ?_, scalar ▸ mem.scalarValid, ?_, ?_⟩
    · rw [point]; exact fun a h => mem.pointAway a ⟨inside a h.1,h.2⟩
    · intro a h; exact path.keeps_read a 1 (mem.pointRead a (point ▸ h))
    · rw [scalar]; exact fun a h => mem.scalarAway a ⟨inside a h.1,h.2⟩
    · intro a h; exact path.keeps_read a 1 (mem.scalarRead a (scalar ▸ h))
  · refine ⟨output ▸ mem.outputValid,?_,(fun op => output ▸ mem.outputPool op),output ▸ mem.outputOne,
      fun i => output ▸ mem.outputCode i,?_,?_⟩
    · rw [output]; exact fun a h => mem.outputAway a ⟨inside a h.1,h.2⟩
    · intro a h; rw [path.keeps_write a 1]; exact mem.outputWrite a (output ▸ h)
    · rw [cap.result]; exact mem.outputAligned

#print axioms entry_workspace
end Crypto.BlsG1Mul.ARM64.Standard
