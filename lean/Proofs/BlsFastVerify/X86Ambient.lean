import Proofs.BlsCoreVerify.X86Ambient
import Proofs.BlsFastVerify.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsFastVerify.X86_64.Stages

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
abbrev sumFamily (fast : Bool) (base : Val) :=
  BlsAggregateKeys.X86_64.family fast (CallSite.aggregate.target fast base)

structure Images (l : Layout) (msg : Input l.hash l.msg) (base top : Val) (sc : BorrowScope) : Prop where
  sum : ∀ r j, j < byteLength ((sumFamily hasADX base).bytes r) →
    sc.protected ((sumFamily hasADX base).address r + BitVec.ofNat 64 j)
  core : ∀ k, BlsCoreVerify.X86_64.Stages.Images (l.core k) msg (coreBase hasADX base) top sc

def Encoding (base : Val) (fast : Bool) (auth : Authority) {sc : BorrowScope} (env : Environment sc)
    (tick : Nat) (origin s : Cpu) (e : List Event) (t : Cpu) : Prop :=
  match fast with
  | false => LinkedSchedule (BlsG1Compress.X86_64.linked (CallSite.compress.target fast base)
      (BlsG1Compress.X86_64.affineEntry origin)) auth env tick s e t
  | true => LinkedSchedule (BlsG1Compress.X86_64.ADX.linked (CallSite.compress.target fast base)
      (BlsG1Compress.X86_64.ADX.affineEntry origin)) auth env tick s e t

inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | aggregate {tick s e t} (run : LinkedSchedule (sumFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | encode {tick origin s e t} (run : Encoding base hasADX auth env tick origin s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsCoreVerify.X86_64.Stages.Scheduled (coreBase hasADX base)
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

omit [FeatureProfile] in
theorem encode_path {fast : Bool} (run : EncodeTrace base fast auth s e t)
    (site : EncodeSite base fast auth s) (rights : ScopedAuthority sc auth) :
    Permits sc e ∧ ∀ (env : Environment sc) (tick : Nat) (m : Mem), KeepsBorrowed sc s.mem.read m.read →
    ∃ out, Encoding base fast auth env tick s {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read := by
  cases fast <;> simp only [EncodeTrace,EncodeSite,Encoding] at run site ⊢
  · exact ⟨run.borrowed_accesses rights,fun env => run.scheduled env rights
      (fun r j hj => rights.exec _ ((site.codeRights r).code j hj).2)⟩
  · exact ⟨run.borrowed_accesses rights,fun env => run.scheduled env rights
      (fun r j hj => rights.exec _ ((site.codeRights r).code j hj).2)⟩

theorem Journey.fixed (h : Journey base auth g msg dst s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | aggregate r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | encode _ r =>
    unfold EncodeTrace at r
    split at r <;> exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | core _ _ r => exact r.fixed
  | append _ _ i j => exact j.trans i

theorem Journey.realize (h : Journey base auth g msg dst s e t)
    (p : Setup l msg dst base auth g a) (rights : ScopedAuthority sc auth)
    (policy : Policy l.hash (BlsCoreVerify.X86_64.Stages.hashBase hasADX (coreBase hasADX base)) auth sc)
    (images : Images l msg base top sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc s e t := by
  induction h with
  | wrapper r => exact Realized.wrapper p.entry rights r
  | aggregate r =>
    refine ⟨r.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := r.scheduled env rights images.sum tick m same
    exact ⟨out,.aggregate path,held⟩
  | encode site r =>
    obtain ⟨acc,go⟩ := encode_path r site rights
    refine ⟨acc,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := go env tick m same
    exact ⟨out,.encode path,held⟩
  | core k entry r =>
    have w := r.realize entry policy (images.core k) inc witness
    refine ⟨w.access,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := w.run env tick m same
    exact ⟨out,.worker path,held⟩
  | append _ _ i j => exact i.append j

#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms encode_path
#print axioms Journey.fixed
#print axioms Journey.realize

end Crypto.BlsFastVerify.X86_64.Stages
