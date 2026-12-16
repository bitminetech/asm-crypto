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

variable {another : BorrowScope}

theorem signed_pair (c d : BlsG2MulNegX.X86_64.Resources (target base .signed))
    (l : Included (BlsG2MulNegX.X86_64.scopeAt (target base .signed) c.cpu) wide)
    (r : Included (BlsG2MulNegX.X86_64.scopeAt (target base .signed) d.cpu) another)
    (same : Public .signed c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .signed ∧ Outcome base c.authority wide .signed c.cpu x e ∧
      Outcome base d.authority another .signed d.cpu y e := by
  obtain ⟨x,e,a1,b1,z1⟩ := BlsG2MulNegX.X86_64.native_call (BlsG2MulNegX.X86_64.clip c)
  obtain ⟨y,g,a2,b2,z2⟩ := BlsG2MulNegX.X86_64.native_call (BlsG2MulNegX.X86_64.clip d)
  have eq : e = g := BlsG2MulNegX.X86_64.call_events b1 b2
    ⟨same.stack,same.x,same.y (by decide),same.z (.inl rfl),same.linkEq⟩
  have h1 : Outcome base c.authority wide .signed c.cpu x e := by
    refine ⟨signed_walk c l a1,z1.pc,z1.stack,z1.live,z1.saved,⟨z1.plus,z1.minus⟩,?_⟩
    intro p sp away
    apply z1.outside
    rintro ⟨j,u⟩
    cases j with
    | stack => exact sp u
    | pos => exact away (.inl u)
    | neg => exact away (.inr u)
  have h2 : Outcome base d.authority another .signed d.cpu y g := by
    refine ⟨signed_walk d r a2,z2.pc,z2.stack,z2.live,z2.saved,⟨z2.plus,z2.minus⟩,?_⟩
    intro p sp away
    apply z2.outside
    rintro ⟨j,u⟩
    cases j with
    | stack => exact sp u
    | pos => exact away (.inl u)
    | neg => exact away (.inr u)
  exact ⟨x,y,e,BlsG2MulNegX.X86_64.call_count b1,h1,eq.symm ▸ h2⟩

#print axioms signed_pair

theorem add_pair (c d : BlsG2Add.X86_64.Resources (target base .add))
    (l : Included (BlsG2Add.X86_64.scopeAt (target base .add) c.cpu) wide)
    (r : Included (BlsG2Add.X86_64.scopeAt (target base .add) d.cpu) another)
    (same : Public .add c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .add ∧ Outcome base c.authority wide .add c.cpu x e ∧
      Outcome base d.authority another .add d.cpu y e := by
  obtain ⟨x,e,a1,b1,z1⟩ := BlsG2Add.X86_64.native_call (BlsG2Add.X86_64.clip c)
  obtain ⟨y,g,a2,b2,z2⟩ := BlsG2Add.X86_64.native_call (BlsG2Add.X86_64.clip d)
  have eq : e = g := BlsG2Add.X86_64.call_public (BlsG2Add.X86_64.clip c) (BlsG2Add.X86_64.clip d)
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.z (.inr rfl),same.linkEq⟩ b1 b2
  have h1 : Outcome base c.authority wide .add c.cpu x e := by
    have ret := z1.caller
    exact ⟨add_walk c l a1,ret.pc,ret.stack,ret.live,ret.saved,z1.value,z1.outside⟩
  have h2 : Outcome base d.authority another .add d.cpu y g := by
    have ret := z2.caller
    exact ⟨add_walk d r a2,ret.pc,ret.stack,ret.live,ret.saved,z2.value,z2.outside⟩
  exact ⟨x,y,e,(BlsG2Add.X86_64.route_count b1).le,h1,eq.symm ▸ h2⟩

#print axioms add_pair

theorem double_pair (c d : BlsG2Double.X86_64.Resources (target base .double))
    (l : Included (BlsG2Double.X86_64.scopeAt (target base .double) c.cpu) wide)
    (r : Included (BlsG2Double.X86_64.scopeAt (target base .double) d.cpu) another)
    (same : Public .double c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .double ∧ Outcome base c.authority wide .double c.cpu x e ∧
      Outcome base d.authority another .double d.cpu y e := by
  obtain ⟨x,e,a1,b1,z1⟩ := BlsG2Double.X86_64.serial (BlsG2Double.X86_64.clip c)
  obtain ⟨y,g,a2,b2,z2⟩ := BlsG2Double.X86_64.serial (BlsG2Double.X86_64.clip d)
  have eq : e = g := BlsG2Double.X86_64.transcript_public (BlsG2Double.X86_64.clip c) (BlsG2Double.X86_64.clip d)
    ⟨same.pc,same.stack,same.x,same.y (by decide),same.linkEq⟩ b1 b2
  have h1 : Outcome base c.authority wide .double c.cpu x e := by
    have ret := z1.caller
    exact ⟨double_walk c l a1,ret.pc,ret.stack,ret.live,ret.saved,z1.value,z1.outside⟩
  have h2 : Outcome base d.authority another .double d.cpu y g := by
    have ret := z2.caller
    exact ⟨double_walk d r a2,ret.pc,ret.stack,ret.live,ret.saved,z2.value,z2.outside⟩
  exact ⟨x,y,e,(BlsG2Double.X86_64.transcript_count b1).le,h1,eq.symm ▸ h2⟩

#print axioms double_pair

open Crypto.BlsG2Neg.X86_64 (prepare_call ready_call fp2_returned finish native_path native_result callEvent)

theorem neg_complete (c : BlsG2Neg.X86_64.Invocation (target base .neg))
    (incl : Included (BlsG2Neg.X86_64.scope (target base .neg) c.cpu) wide) :
    ∃ t x y z, Outcome base c.callerAuthority wide .neg c.cpu t (x ++ [callEvent c.cpu] ++ y ++ z) ∧
      BlsG2Neg.X86_64.Path c x y z := by
  have initial := prepare_call c
  have ready := ready_call c initial
  have negated := fp2_returned c ready
  have final := BlsG2Neg.X86_64.finish c initial ready negated
  obtain ⟨x,y,z,path⟩ := native_path c initial ready negated final
  have result := native_result c initial ready negated final path.actual.keeps_platform
  refine ⟨_,x,y,z,⟨neg_walk c incl path.actual,result.returns,result.stack,result.live,
    result.saved,result.ethlib,?_⟩,path⟩
  exact fun p sp away => path.actual.keeps_unwritable p (fun w => w.2.elim away sp)

theorem neg_pair (c d : BlsG2Neg.X86_64.Invocation (target base .neg))
    (l : Included (BlsG2Neg.X86_64.scope (target base .neg) c.cpu) wide)
    (r : Included (BlsG2Neg.X86_64.scope (target base .neg) d.cpu) another)
    (same : Public .neg c.cpu d.cpu) :
    ∃ x y e, e.length ≤ bound .neg ∧ Outcome base c.callerAuthority wide .neg c.cpu x e ∧
      Outcome base d.callerAuthority another .neg d.cpu y e := by
  obtain ⟨x,_,_,_,left,p⟩ := neg_complete c l
  obtain ⟨y,_,_,_,right,q⟩ := neg_complete d r
  have eq := BlsG2Neg.X86_64.trace_public p q ⟨same.x,same.y (by decide),same.stack,same.linkEq⟩
  rw [←eq] at right
  exact ⟨x,y,_,BlsG2Neg.X86_64.path_bound p,left,right⟩

#print axioms neg_pair
end Crypto.BlsClearCofactor.X86_64
