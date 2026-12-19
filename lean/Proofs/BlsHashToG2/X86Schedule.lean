import Proofs.BlsHashToG2.X86Serial
import Proofs.BlsHashToG2Point.X86Invocation
import Proofs.BlsG2Affine.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsHashToG2.X86_64.Stages

end Crypto.BlsHashToG2.X86_64.Stages

namespace Crypto.BlsHashToG2Point.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)
variable [FeatureProfile]
variable {base top : Val} {auth : Authority} {l : Layout} {sc : BorrowScope} {c : Context}
  {s t u v a : Cpu} {e f : List Event} {g : Grant l c top}
  {msg : Input l l.msg} {dst : Input l l.dst}
attribute [local instance] isoProfile

theorem Serial.ambient (h : Serial base auth g msg dst a e s) (p : Policy l base auth sc)
    (inc : Included c.sc sc) (witness : Environment sc) :
    Realized base c auth sc a e s := by
  cases h with
  | finish body ret =>
    cases body with
    | @run start mid last pre work post x _ y z _ =>
      have first := x.realize (c := c) p
      have rest := (z.append ret).realize (c := c) p

      have middle : Realized base c auth sc start work mid := by
        constructor
        · obtain ⟨_,_,_,access⟩ := schedule_worker inc y.path witness 0 start.mem (.refl _ _)
          exact access
        · intro env tick m same
          obtain ⟨n,digest,h,_⟩ := schedule_worker inc y.path env tick m same
          exact ⟨n,.worker digest,h⟩
      rw [List.append_assoc]
      exact (first.append middle).append rest


end Crypto.BlsHashToG2Point.X86_64.Stages

namespace Crypto.BlsHashToG2.X86_64.Stages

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
  {s t u v a : Cpu} {e f : List Event} {g : Grant l.child c top}
  {msg : Input l.child l.msg} {dst : Input l.child l.dst}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsHashToG2Point.X86_64.Stages.Scheduled (workerBase base)
      c auth env tick s e t) : Scheduled base c auth env tick s e t
  | affine {tick s e t} {start : Cpu} (pc : start.rip = affineBase base)
      (run : BlsG2Affine.X86_64.ScheduledPath start
        (childAuthority auth (BlsG2Affine.X86_64.scope start)) env tick s e t) :
      Scheduled base c auth env tick s e t
  | plain {tick s e t} (speed : hasADX = false) (small : BorrowScope)
      (run : LinkedSchedule (BlsFpToBytes.X86_64.StandardCall.family (encodedBase base))
        (childAuthority auth small) env tick s e t) : Scheduled base c auth env tick s e t
  | adx {tick s e t} (speed : hasADX = true) (small : BorrowScope)
      (run : LinkedSchedule (BlsFpToBytes.X86_64.ADX.family (encodedBase base))
        (childAuthority auth small) env tick s e t) : Scheduled base c auth env tick s e t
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

omit [FeatureProfile] in
theorem clip_rights (rights : ScopedAuthority sc auth) (small : BorrowScope) :
    ScopedAuthority sc (childAuthority auth small) :=
  ⟨fun p h => rights.read p h.1,fun p h => rights.write p h.1,fun p h => rights.exec p h.1⟩

theorem Through.realize (h : Through base auth g msg dst a e s)
    (p : Entry l msg dst base hasADX auth a)
    (k : BlsHashToG2Point.X86_64.Stages.Policy l.child (workerBase base) auth sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc a e s := by
  cases h with
  | run front point =>
    have child := point.ambient k inc witness
    refine (Realized.wrapper p k.rights front).append ⟨child.access,?_⟩
    intro env tick m same
    obtain ⟨out,r,held⟩ := child.run env tick m same
    exact ⟨out,.worker r,held⟩

#print axioms Crypto.BlsHashToG2Point.X86_64.Stages.Serial.ambient
#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms clip_rights
#print axioms Through.realize

end Crypto.BlsHashToG2.X86_64.Stages
