import Proofs.BlsFastVerify.X86Ambient
import Proofs.BlsEthFastAggregateVerify.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsEthFastAggregateVerify.X86_64.Stages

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
  {s t u v a : Cpu} {e f : List Event} {g : l.verifies → Grant l.child.hash c top}
  {msg : Input l.child.hash l.msg} {dst : Input l.child.hash EthLib.Cryptography.Bls.Signatures.DST}


open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority)
inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | empty {tick s e t} (run : LinkedSchedule (Empty.family hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : BlsFastVerify.X86_64.Stages.Scheduled (coreBase hasADX base)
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



theorem Realized.empty (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth)
    (run : LinkedReplay (Empty.family hasADX base) auth s e t) : Realized base c auth sc s e t := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env rights
    (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
  exact ⟨out,.empty path,held⟩



open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)
open Crypto.X86_64.SHA (stablePlatform)

theorem Journey.fixed (h : Journey base auth g msg dst s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | empty r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | core _ r => exact r.fixed
  | append _ _ i j => exact j.trans i

theorem Journey.realize (h : Journey base auth g msg dst s e t)
    (p : Setup l msg dst base auth g a) (rights : ScopedAuthority sc auth)
    (policy : l.verifies → Policy l.child.hash (BlsCoreVerify.X86_64.Stages.hashBase hasADX (BlsFastVerify.X86_64.Stages.coreBase hasADX (coreBase hasADX base))) auth sc)
    (images : l.verifies → BlsFastVerify.X86_64.Stages.Images l.child msg (coreBase hasADX base) top sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc s e t := by
  induction h with
  | wrapper r => exact Realized.wrapper p.entry rights r
  | empty r => exact Realized.empty p.entry rights r
  | core fit r =>
    have child := p.entry.worker_setup fit (p.worker fit)
    have w := r.realize child rights (policy fit) (images fit) inc witness
    refine ⟨w.access,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := w.run env tick m same
    exact ⟨out,.worker path,held⟩
  | append _ _ i j => exact i.append j

#print axioms Realized.append
#print axioms Realized.wrapper
#print axioms Realized.empty
#print axioms Journey.fixed
#print axioms Journey.realize

end Crypto.BlsEthFastAggregateVerify.X86_64.Stages
