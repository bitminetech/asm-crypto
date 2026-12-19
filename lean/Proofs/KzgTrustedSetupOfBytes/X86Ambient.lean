import Proofs.KzgTrustedSetupOfBytes.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte platformState Environment byteView ReportedAccess)
open Crypto.X86_64.Linked (Family LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Included Permits)
open Crypto.BlsXmd.X86_64 (Context)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.Keccak256 (byteLength)

open Crypto.X86_64.SHA (stablePlatform)
open Wrapper (target arithmeticFamily)
open Crypto.BlsG1Uncompress.X86_64 (completeFamily)
open Crypto.BlsG2Uncompress.X86_64 (completedFamily)

variable {base : Val} {auth : Authority} {sc : BorrowScope} {fast : Bool}
  {s t u a : Cpu} {e f : List Event}

def Held {I : Type} (image : Family I) (sc : BorrowScope) :=
  ∀ r j, j < byteLength (image.bytes r) → sc.protected (image.address r + BitVec.ofNat 64 j)

structure Images (base : Val) (fast : Bool) (sc : BorrowScope) : Prop where
  first : ∀ c : Series, c.width = 48 → Held (completeFamily fast (target c fast base)) sc
  second : ∀ c : Series, c.width = 96 → Held (completedFamily fast (target c fast base)) sc

inductive Scheduled (base : Val) (fast : Bool) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily fast base) auth env tick s e t) :
      Scheduled base fast auth env tick s e t
  | arithmetic {tick s e t} (run : LinkedSchedule (arithmeticFamily fast base) auth env tick s e t) :
      Scheduled base fast auth env tick s e t
  | first {tick s e t} (c : Series) (run : LinkedSchedule (completeFamily fast (target c fast base)) auth env tick s e t) :
      Scheduled base fast auth env tick s e t
  | second {tick s e t} (c : Series) (run : LinkedSchedule (completedFamily fast (target c fast base)) auth env tick s e t) :
      Scheduled base fast auth env tick s e t
  | append {tick s e t f u} (front : Scheduled base fast auth env tick s e t)
      (back : Scheduled base fast auth env (tick+e.length) t f u) :
      Scheduled base fast auth env tick s (e ++ f) u

structure Realized (base : Val) (fast : Bool) (auth : Authority) (sc : BorrowScope)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  access : Permits sc e
  run : ∀ (env : Environment sc) (tick : Nat) (m : Mem), KeepsBorrowed sc s.mem.read m.read →
    ∃ out, Scheduled base fast auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read

theorem Realized.append (x : Realized base fast auth sc s e t) (y : Realized base fast auth sc t f u) :
    Realized base fast auth sc s (e ++ f) u := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (x.access r) (y.access r),?_⟩
  intro env tick m same
  obtain ⟨n,p,h⟩ := x.run env tick m same
  obtain ⟨o,q,z⟩ := y.run env (tick+e.length) n h
  exact ⟨o,.append p q,z⟩


theorem Journey.fixed (h : Journey base fast auth s e t) :
    stablePlatform t = stablePlatform s := by
  induction h with
  | wrapper r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | arithmetic r => exact BlsXmd.X86_64.stable_of_platform r.keeps_platform
  | first _ _ r => exact BlsXmd.X86_64.stable_of_platform r.run.keeps_platform
  | second _ _ r => exact BlsXmd.X86_64.stable_of_platform r.run.keeps_platform
  | append _ _ i j => exact j.trans i

theorem Journey.realize {v : Input} {l : Layout v} (h : Journey base fast auth s e t)
    (p : Entry l base fast auth a) (rights : ScopedAuthority sc auth)
    (images : Images base fast sc) : Realized base fast auth sc s e t := by
  letI : FeatureProfile := ⟨fast⟩
  induction h with
  | wrapper r =>
    have path := r
    refine ⟨path.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := path.scheduled env rights (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
    exact ⟨out,.wrapper run,held⟩
  | arithmetic r =>
    have path := r
    refine ⟨path.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := path.scheduled env rights (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
    exact ⟨out,.arithmetic run,held⟩
  | first c w r =>
    have path := BlsG2Double.X86_64.weaken_replay (a := G1.restrictParser auth _) (b := auth)
      ⟨fun _ x => x,fun _ x => x.1,fun _ x => x⟩ r.run
    refine ⟨path.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := path.scheduled env rights (images.first c w) tick m same
    exact ⟨out,.first c run,held⟩
  | second c w r =>
    have path := BlsG2Double.X86_64.weaken_replay (a := BlsG2Uncompress.X86_64.callerAuthority fast (target c fast base) _ auth) (b := auth)
      ⟨fun _ x => x.1,fun _ x => x.1,fun _ x => x.1⟩ r.run
    refine ⟨path.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := path.scheduled env rights (images.second c w) tick m same
    exact ⟨out,.second c run,held⟩

  | append _ _ x y => exact x.append y

#print axioms Realized.append
#print axioms Journey.fixed
#print axioms Journey.realize

end Crypto.Kzg.TrustedSetupOfBytes.X86_64.Stages
