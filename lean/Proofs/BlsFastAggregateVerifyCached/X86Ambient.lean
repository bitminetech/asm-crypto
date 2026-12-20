import Proofs.BlsCoreVerify.X86Ambient
import Proofs.BlsCoreVerifyPoint.X86Ambient
import Proofs.BlsFastAggregateVerifyCached.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastAggregateVerifyCached.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
open Crypto.BlsHashToG2Point (Input)
open Crypto.BlsHashToG2Point.X86_64 (Grant)
local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨hasADX⟩
variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : l.fits → Grant l.hash c top}
  {msg : Input l.hash l.msg} {dst : Input l.hash EthLib.Cryptography.Bls.Signatures.DST}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | locate {tick s e t} (run : LinkedSchedule (locateFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | repeatMove {tick s e t} (run : LinkedSchedule (repFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | validation {tick s e t} (run : LinkedSchedule (BlsKeyValidatePoint.X86_64.family hasADX (validator hasADX base)) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | addition {tick s e t} (run : LinkedSchedule (BlsG1AddAffine.X86_64.family (Std.adder base)) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | adx {tick s e t} (run : LinkedSchedule (BlsG1AddAffine.X86_64.ADX.family (ADX.adder base)) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsCoreVerifyPoint.X86_64.Stages.Scheduled (CallSite.core.target hasADX base)
      c auth env tick s e t) : Scheduled base c auth env tick s e t
  | append {tick s e t f u} (front : Scheduled base c auth env tick s e t)
      (back : Scheduled base c auth env (tick+e.length) t f u) :
      Scheduled base c auth env tick s (e ++ f) u

structure Realized (base : Val) (c : Context) (auth : Authority) (sc : BorrowScope)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  access : Permits sc e
  run : ∀ (env : Environment sc) (tick : Nat) (m : Mem), KeepsBorrowed sc s.mem.read m.read →
    ∃ out, Scheduled base c auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read

theorem Realized.append (x : Realized base c auth sc s e t) (y : Realized base c auth sc t f u) :
    Realized base c auth sc s (e ++ f) u := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (x.access r) (y.access r),?_⟩
  intro env tick m same
  obtain ⟨n,p,h⟩ := x.run env tick m same
  obtain ⟨o,q,z⟩ := y.run env (tick+e.length) n h
  exact ⟨o,.append p q,z⟩

theorem Realized.wrapper (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth)
    (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Realized base c auth sc s e t := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env rights
    (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
  exact ⟨out,.wrapper path,held⟩



open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)
open Crypto.X86_64.SHA (stablePlatform)


structure Images (base : Val) (sc : BorrowScope) : Prop where
  validation : ∀ r j, j < byteLength ((BlsKeyValidatePoint.X86_64.family hasADX (validator hasADX base)).bytes r) →
    sc.protected ((BlsKeyValidatePoint.X86_64.family hasADX (validator hasADX base)).address r + BitVec.ofNat 64 j)
  addition : ∀ r j, j < byteLength ((BlsG1AddAffine.X86_64.family (Std.adder base)).bytes r) →
    sc.protected ((BlsG1AddAffine.X86_64.family (Std.adder base)).address r + BitVec.ofNat 64 j)
  adx : ∀ r j, j < byteLength ((BlsG1AddAffine.X86_64.ADX.family (ADX.adder base)).bytes r) →
    sc.protected ((BlsG1AddAffine.X86_64.ADX.family (ADX.adder base)).address r + BitVec.ofNat 64 j)

theorem Traverse.fixed (h : Traverse hasADX base auth s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r | locate r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | append _ _ i j => exact j.trans i

theorem Journey.fixed (h : Journey hasADX base auth s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r => exact r.fixed
  | validate r => exact BlsXmd.X86_64.stable_of_platform r.platform
  | add r =>
    unfold AdditionRun at r
    split at r <;> exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | move r =>
    obtain ⟨_,_,_,_,p,q⟩ := r
    exact BlsXmd.X86_64.stable_of_platform (q.keeps_platform.trans p.keeps_platform)
  | append _ _ i j => exact j.trans i

theorem Full.fixed (h : Full base auth g msg dst s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | outer r => exact r.fixed
  | core _ _ _ r => exact r.fixed
  | append _ _ i j => exact j.trans i

theorem Traverse.realize (h : Traverse hasADX base auth s e t)
    (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth) :
    Realized base c auth sc s e t := by
  induction h with
  | wrapper r => exact Realized.wrapper p rights r
  | locate r =>
    refine ⟨r.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := r.scheduled env rights
      (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
    exact ⟨out,.locate path,held⟩
  | append _ _ i j => exact i.append j

theorem Journey.realize (h : Journey hasADX base auth s e t)
    (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth)
    (images : Images base sc) : Realized base c auth sc s e t := by
  induction h with
  | wrapper r => exact r.realize p rights
  | validate r =>
    refine ⟨r.widen.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := r.widen.scheduled env rights images.validation tick m same
    exact ⟨out,.validation path,held⟩
  | move r =>
    obtain ⟨x,y,v,rfl,b,d⟩ := r
    refine (Realized.wrapper p rights b).append ⟨d.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := d.scheduled env rights
      (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
    exact ⟨out,.repeatMove path,held⟩
  | add r =>
    unfold AdditionRun at r
    split at r
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,path,held⟩ := r.scheduled env rights images.adx tick m same
      exact ⟨out,.adx path,held⟩
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,path,held⟩ := r.scheduled env rights images.addition tick m same
      exact ⟨out,.addition path,held⟩
  | append _ _ i j => exact i.append j

theorem Full.realize (h : Full base auth g msg dst s e t)
    (p : Setup l msg dst base auth g a) (rights : ScopedAuthority sc auth)
    (images : Images base sc) (policy : l.fits → Policy l.hash (BlsCoreVerifyPoint.X86_64.Stages.hashBase hasADX (CallSite.core.target hasADX base)) auth sc)
    (sites : l.fits → ∀ k : Crypto.BlsMillerLoop.Stack, BlsCoreVerifyPoint.X86_64.Stages.Images (l.core k) msg (CallSite.core.target hasADX base) top sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc s e t := by
  induction h with
  | outer r => exact r.realize p.entry rights images
  | core k fit entry r =>
    have w := r.realize entry (policy fit) (sites fit k) inc witness
    refine ⟨w.access,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := w.run env tick m same
    exact ⟨out,.worker path,held⟩
  | append _ _ i j => exact i.append j

#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms Traverse.fixed
#print axioms Journey.fixed
#print axioms Full.fixed
#print axioms Traverse.realize
#print axioms Journey.realize
#print axioms Full.realize

end Crypto.BlsFastAggregateVerifyCached.X86_64.Stages
