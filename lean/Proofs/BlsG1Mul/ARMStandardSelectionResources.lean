import Proofs.BlsG1Mul.ARMStandardChosenReady

set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_read caller_region_write)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFp12Conjugate (slice_inside)

def scalarRegion (s : State) : Region := ⟨s.readReg64 .x22, 32⟩
def sourceRegion (s : State) : Region := pointRegion (s.readReg64 .x20)

structure SelectionResources (s : State) : Prop where
  pointValid : (sourceRegion s).Valid
  pointAway : (activeStack s).Disjoint (sourceRegion s)
  pointRead : ∀ p, (sourceRegion s).Contains p → s.mem.canRead p 1 = true
  scalarValid : (scalarRegion s).Valid
  scalarAway : (activeStack s).Disjoint (scalarRegion s)
  scalarRead : ∀ p, (scalarRegion s).Contains p → s.mem.canRead p 1 = true

theorem selection_grants (s : State) (i : Fin 256) (work : Workspace s) (res : SelectionResources s) :
    s.mem.canRead (scalarAddr s i) 8 = true ∧
    (∀ j, j < 18 → s.mem.canRead (s.sp + 144#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 144#64 + offset j) 8 = true) ∧
    SourceApart (s.sp+144#64) (s.readReg64 .x20) := by
  have shape := workspace_regions s work.valid
  have inside (p : BitVec 64) (h : (selectedRegion s).Contains p) : (activeStack s).Contains p := by
    rw [selected_slice] at h
    exact slice_inside _ _ _ work.valid (by change _ ≤ 1856; decide) (by decide) p h
  have away : (selectedRegion s).Disjoint (sourceRegion s) := by
    intro p h
    exact res.pointAway p ⟨inside p h.1, h.2⟩
  refine ⟨?_, ?_, ?_⟩
  · change s.mem.canRead ((scalarRegion s).base + BitVec.ofNat 64 (8 * (i.val / 64))) 8 = true
    apply caller_region_read _ _ res.scalarValid res.scalarRead
    change 8 * (i.val / 64) + 8 ≤ 32
    have := i.isLt
    omega
  · intro j hj
    constructor
    · change s.mem.canRead ((selectedRegion s).base + BitVec.ofNat 64 (8 * j)) 8 = true
      exact caller_region_read _ _ shape.2.1 (fun p h => work.read p (inside p h)) _ _ (by change 8*j+8 ≤ 144; omega)
    constructor
    · change s.mem.canRead ((sourceRegion s).base + BitVec.ofNat 64 (8 * j)) 8 = true
      exact caller_region_read _ _ res.pointValid res.pointRead _ _ (by change 8*j+8 ≤ 144; omega)
    · change s.mem.canWrite ((selectedRegion s).base + BitVec.ofNat 64 (8 * j)) 8 = true
      exact caller_region_write _ _ shape.2.1 (fun p h => work.write p (inside p h)) _ _ (by change 8*j+8 ≤ 144; omega)
  · exact sourceApart_of_disjoint _ _ shape.2.1 res.pointValid away

#print axioms selection_grants
end Crypto.BlsG1Mul.ARM64.Standard
