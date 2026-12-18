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

local instance profileX86ADXPsiPair : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩
open Crypto.BlsPsi.X86_64.ADX
variable {another : BorrowScope}

theorem psiADX_complete (mode : hasADX = true) (c : Caller (target base .psi))
    (incl : Included (scope (target base .psi) c.cpu) wide)
    {v last : Cpu} {affineEvents coordinateEvents : List Event}
    (affine : Crypto.BlsG2Affine.X86_64.Path (affineCPU (target base .psi) c.cpu) (affineCall (clip c)).authority
      (affineCPU (target base .psi) c.cpu) affineEvents v)
    (coords : CoordinateRun (clip c) v last coordinateEvents) :
    Outcome base c.authority wide .psi c.cpu (finished last)
      (trace c.cpu affineEvents coordinateEvents last) := by
  obtain ⟨tail,serial⟩ := complete_tail coords.result
  have path : Native (clip c) c.cpu (trace c.cpu affineEvents coordinateEvents last) (finished last) := by
    simpa only [trace,List.append_assoc] using Native.append (.wrapper (through_affine_setup (clip c)))
      (.append (.affine affine) (.append coords.path tail))
  refine ⟨⟨.psiADX mode (serial_original c path),path.platform,incl.permissions path.borrowed,?_⟩,
    serial.ret,serial.stack,serial.live,serial.regs,serial.point,serial.memory⟩
  intro outer inc env tick m h
  obtain ⟨mem,walk,same⟩ := Cofactor.schedule path (incl.trans inc) env tick m h
  exact ⟨mem,.psiADX mode (Cofactor.original c walk),same⟩

theorem psiADX_pair (mode : hasADX = true) (c d : Caller (target base .psi))
    (l : Included (scope (target base .psi) c.cpu) wide)
    (r : Included (scope (target base .psi) d.cpu) another)
    (same : Public .psi c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .psi ∧ Outcome base c.authority wide .psi c.cpu x e ∧
      Outcome base d.authority another .psi d.cpu y e := by
  have pub : SamePublic c.cpu d.cpu := ⟨same.pc,same.stack,same.x,same.y (by decide),same.linkEq⟩
  obtain ⟨v,w,events,limit,pc,pd,rc,rd⟩ := affine_pair (clip c) (clip d) pub
  obtain ⟨u,coordsC,runC⟩ := through_coordinates rc
  obtain ⟨z,coordsD,runD⟩ := through_coordinates rd
  have left := psiADX_complete (base := base) mode c l pc runC
  have right := psiADX_complete (base := base) mode d r pd runD
  have matching : trace c.cpu events coordsC u = trace d.cpu events coordsD z := by
    rw [trace,trace,affine_entry_public pub c.live d.live,
      coordinate_run_public runC runD (affine_returned rc) (affine_returned rd) pub.2.1,
      complete_tail_public runC.result runD.result pub]
  rw [← matching] at right
  refine ⟨_,_,_,?_,left,right⟩
  simp only [bound,mode,ite_true,trace,instructionBound,List.length_append]
  have h := affine_prefix_bound c.cpu
  have b := coordinates_bound runC
  have t := tail_bound u
  omega

#print axioms psiADX_complete
#print axioms psiADX_pair

end Crypto.BlsClearCofactor.X86_64
