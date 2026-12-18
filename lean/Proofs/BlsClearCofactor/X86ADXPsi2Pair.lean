import Proofs.BlsClearCofactor.X86Outcome

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

namespace Crypto.BlsClearCofactor.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG2Mul.Standard.X86_64 (parentTrace callAt called)
open Crypto.BlsClearCofactorImage
open Crypto.X86_64 (Event DataByte byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Poly1305.X86_64 (DataGrants CodeAuthority)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)


open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.BlsG2Double.X86_64 (hasADX)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsFp6Mul.X86_64 (Subset)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.BlsG2Mul (Canonical Holds)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base : Val} {a b : Authority} {s t u : Cpu} {e f : Trace} {wide : BorrowScope}

open Crypto.X86_64 (savedReg)
open Crypto.HMACSHA256 (stackRegion stackRegion_valid)
variable {k : Callee}

local instance profileX86ADXPsi2Pair : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
open Crypto.BlsPsi2.X86_64.ADX
variable {another : BorrowScope}

attribute [local irreducible] affineCPU finalCPU fullTrace scaleCPU scaledCPU selectedCPU negInput negOutput normalInput returnedInput
theorem psi2ADX_complete (mode : hasADX = true) (c : Caller (target base .psi2))
    (incl : Included (scope (target base .psi2) c.cpu) wide)
    {v : Cpu} {r : AffineResult (affineCall (clip c)) v}
    {affineEvents scaleEvents : List Event} {route}
    (path : Crypto.BlsG2Affine.X86_64.Path (affineCall (clip c)).cpu (affineCall (clip c)).authority
      (affineCall (clip c)).cpu affineEvents v)
    (o : Outer (clip c) v r scaleEvents route) :
    Outcome base c.authority wide .psi2 c.cpu (finalCPU (target base .psi2) v)
      (fullTrace (target base .psi2) c.cpu v affineEvents scaleEvents route.events) := by
  have serial := (outer_serial o).2
  refine ⟨⟨.psi2ADX mode (serial_original c path o),serial.platform,
    incl.permissions (full_accesses path o),?_⟩,serial.returns,serial.stack,serial.live,serial.regs,
    serial.point,serial.frame⟩
  intro outer inc env tick m h
  obtain ⟨mem,walk,same⟩ := Cofactor.schedule_full o path (incl.trans inc) env tick m h
  exact ⟨mem,.psi2ADX mode (Cofactor.original c walk),same⟩

theorem psi2ADX_pair (mode : hasADX = true) (c d : Caller (target base .psi2))
    (l : Included (scope (target base .psi2) c.cpu) wide)
    (r : Included (scope (target base .psi2) d.cpu) another)
    (same : Public .psi2 c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .psi2 ∧ Outcome base c.authority wide .psi2 c.cpu x e ∧
      Outcome base d.authority another .psi2 d.cpu y e := by
  have pub : SamePublic c.cpu d.cpu := ⟨same.pc,same.stack,same.x,same.linkEq⟩
  obtain ⟨v,w,events,limit,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) pub
  obtain ⟨sx,nx,x⟩ := outer rc
  obtain ⟨sy,ny,y⟩ := outer rd
  have left := psi2ADX_complete (base := base) mode c l pc x
  have right := psi2ADX_complete (base := base) mode d r pd y
  have eq : fullTrace (target base .psi2) c.cpu v events sx nx.events =
      fullTrace (target base .psi2) d.cpu w events sy ny.events := full_trace_public x y pub events
  rw [← eq] at right
  refine ⟨_,_,_,?_,left,right⟩
  simp only [bound,mode,ite_true]
  exact full_bound x limit

#print axioms psi2ADX_complete
#print axioms psi2ADX_pair

end Crypto.BlsClearCofactor.X86_64
