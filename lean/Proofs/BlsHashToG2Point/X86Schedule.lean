import Proofs.BlsHashToG2Point.X86Policy
import Proofs.BlsG2Add.X86Linked
import Proofs.BlsIsoMapG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency true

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

inductive Scheduled (base : Val) (c : Context) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t}
      (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | worker {tick s e t} (run : WorkerSchedule c env tick s e t) :
      Scheduled base c auth env tick s e t
  | field (site : CallSite) {tick s e t}
      (run : LinkedSchedule (BlsFpFromBytes64.X86_64.family fieldProfile
        (site.target hasADX base)) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | map (site : CallSite) {tick s e t}
      (run : BlsSimpleSwu.X86_64.Scheduled hasADX (site.target hasADX base) auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | iso (site : CallSite) (start : Cpu) (pc : start.rip = site.target hasADX base)
      {tick s e t} (run : BlsIsoMapG2.X86_64.ScheduledPath start auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | add (site : CallSite) (start : Cpu) (pc : start.rip = site.target hasADX base)
      {tick s e t} (run : BlsG2Add.X86_64.ScheduledPath start auth env tick s e t) :
      Scheduled base c auth env tick s e t
  | clear {tick s e t} (run : BlsClearCofactor.X86_64.Scheduled
      (CallSite.clear.target hasADX base) auth env tick s e t) :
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

#print axioms Realized.append

end Crypto.BlsHashToG2Point.X86_64.Stages
