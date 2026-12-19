import Proofs.BlsCoreVerify.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerify.X86_64.Stages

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
  {s t u v a : Cpu} {e f : List Event} {g : Grant l.hash c top}
  {msg : Input l.hash l.msg} {dst : Input l.hash EthLib.Cryptography.Bls.Signatures.DST}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsHashToG2Point.X86_64.Stages.Scheduled (hashBase hasADX base)
      c auth env tick s e t) : Scheduled base c auth env tick s e t
  | parser {tick s e t}
      (run : LinkedSchedule (BlsG2Uncompress.X86_64.completedFamily hasADX (parserBase hasADX base))
        auth env tick s e t) : Scheduled base c auth env tick s e t
  | validation {tick s e t}
      (run : LinkedSchedule (BlsKeyValidatePoint.X86_64.family hasADX (keyBase base))
        auth env tick s e t) : Scheduled base c auth env tick s e t
  | subgroup {tick s e t}
      (run : BlsG2InSubgroup.X86_64.Scheduled (groupBase hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | negate {tick s e t}
      (run : BlsG1Neg.X86Profiles.LinkedSchedule hasADX (negBase hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | pairing {tick s e t} {start : Cpu} (pc : start.rip = CallSite.pair.target hasADX base)
      (run : BlsPairingCheck.X86_64.ScheduledPath start auth env tick s e t) :
      Scheduled base c auth env tick s e t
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


open Crypto.BlsG2Uncompress.X86_64 (completedFamily)
open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)
open Crypto.BlsHashToG2Point (savedAt)
open Crypto.BlsMillerLoop (Stack)

structure Images (l : Layout) (msg : Input l.hash l.msg) (base top : Val) (sc : BorrowScope) : Prop where
  parser : ∀ r j, j < byteLength ((completedFamily hasADX (parserBase hasADX base)).bytes r) →
    sc.protected ((completedFamily hasADX (parserBase hasADX base)).address r + BitVec.ofNat 64 j)
  validation : ∀ r j, j < byteLength ((BlsKeyValidatePoint.X86_64.family hasADX (keyBase base)).bytes r) →
    sc.protected ((BlsKeyValidatePoint.X86_64.family hasADX (keyBase base)).address r + BitVec.ofNat 64 j)
  group : ∀ {k : Stack} {s : Cpu}, top = savedAt k.child 56 →
    Landing l msg k hasADX base .group s →
    Included (BlsG2InSubgroup.X86_64.scopeAt (groupBase hasADX base) s) sc
  negate : ∀ (r : BlsG1Neg.X86Profiles.Image) j, j < byteLength (r.bytes hasADX) →
    sc.protected (r.address hasADX (negBase hasADX base) + BitVec.ofNat 64 j)
  pairing : ∀ s : Cpu, s.rip = CallSite.pair.target hasADX base →
    BlsPairingCheck.X86_64.ImageBorrow s sc

theorem NegRun.widen (h : NegRun hasADX base auth s e t) :
    BlsG1Neg.X86Profiles.LinkedReplay hasADX base auth s e t := by
  obtain ⟨r,rfl,rfl,_,_,_,path,rfl,rfl⟩ := h
  exact path.actual.weaken ⟨fun _ x => x.1,fun _ x => x.1,fun _ x => x.1⟩

theorem ParseRun.widen (h : ParseRun hasADX base auth s e t) :
    LinkedReplay (completedFamily hasADX base) auth s e t :=
  BlsG2Double.X86_64.weaken_replay (a := BlsG2Uncompress.X86_64.callerAuthority hasADX base s auth)
    ⟨fun _ x => x.1,fun _ x => x.1,fun _ x => x.1⟩ h.run

theorem KeyRun.widen (h : KeyRun hasADX base auth s e t) :
    LinkedReplay (BlsKeyValidatePoint.X86_64.family hasADX base) auth s e t :=
  BlsG2Double.X86_64.weaken_replay (a := BlsKeyValidatePoint.X86_64.callerAuthority hasADX base s auth)
    ⟨fun _ x => x.1,fun _ x => x.1,fun _ x => x.1⟩ h.run

theorem Journey.realize (h : Journey base auth g msg dst s e t)
    (p : Entry l msg dst base hasADX auth a) (k : Policy l.hash (hashBase hasADX base) auth sc)
    (images : Images l msg base top sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc s e t := by
  have rights := k.rights
  induction h with
  | wrapper r => exact Realized.wrapper p rights r
  | parse _ _ r =>
    refine ⟨r.widen.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.widen.scheduled env rights images.parser tick m same
    exact ⟨out,.parser run,held⟩
  | validate _ _ r =>
    refine ⟨r.widen.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.widen.scheduled env rights images.validation tick m same
    exact ⟨out,.validation run,held⟩
  | group eq land r =>
    have included := images.group eq land
    refine ⟨included.permissions r.run.rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.run.liftSchedule ⟨included.held,included.owned⟩ env tick m same
    exact ⟨out,.subgroup run,held⟩
  | negate _ _ r =>
    have access := r.widen.borrowed_accesses rights
    refine ⟨access,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.widen.scheduled env access images.negate tick m same
    exact ⟨out,.negate run,held⟩
  | hash _ r _ =>
    have child := r.ambient k inc witness
    refine ⟨child.access,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := child.run env tick m same
    exact ⟨out,.worker run,held⟩
  | pairing pc r _ =>
    refine ⟨r.rights rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.scheduled env rights (images.pairing _ pc) tick m same
    exact ⟨out,.pairing pc run,held⟩
  | append _ _ x y => exact x.append y

#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms NegRun.widen
#print axioms ParseRun.widen
#print axioms KeyRun.widen
#print axioms Journey.realize

end Crypto.BlsCoreVerify.X86_64.Stages
