import Proofs.KzgVerifyImpl.X86Serial
import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2800000

namespace Crypto.Kzg.VerifyImpl.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsFp12Conjugate (copyWords)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyImpl.Image

variable {arg : Input} {b : Cpu} {fast : Bool} {auth right : Authority}


open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {sc : BorrowScope} {u : Cpu} {e f : List Event}

def Held {ι : Type} (fam : Family ι) (sc : BorrowScope) :=
  ∀ r j, j < byteLength (fam.bytes r) → sc.protected (fam.address r + BitVec.ofNat 64 j)

structure Images (base : Val) (sc : BorrowScope) : Prop where
  neg : ∀ j < byteLength Crypto.KzgFrNeg.x86Instructions,
    sc.protected (negBase hasADX base + BitVec.ofNat 64 j)
  canon : ∀ r : Crypto.Kzg.FrCanonical.X86_64.Image, ∀ j < byteLength r.bytes,
    sc.protected (Crypto.Kzg.FrCanonical.X86_64.Image.address (canonBase hasADX base) r + BitVec.ofNat 64 j)
  flip : Held (Crypto.BlsG2Uncompress.X86_64.negFamily (flipBase hasADX base)) sc
  addQ : ∀ s : Cpu, s.rip = CallSite.addQ.target hasADX base → Crypto.BlsG2Add.X86_64.ImageBorrow s sc
  pairing : ∀ s : Cpu, s.rip = CallSite.pairing.target hasADX base → Crypto.BlsPairingCheck.X86_64.ImageBorrow s sc
  mulPADX : hasADX = true → Held (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (ADX.mulPBase base)) sc
  mulPScalar : ¬ hasADX = true → Held (Crypto.BlsG1Mul.Standard.X86_64.family (Scalar.mulPBase base)) sc
  addPADX : hasADX = true → Held (Crypto.BlsG1Add.Standard.X86_64.ADX.family (ADX.addPBase base)) sc
  addPScalar : ¬ hasADX = true → Held (Crypto.BlsG1Add.Standard.X86_64.family (Scalar.addPBase base)) sc

inductive Scheduled (base : Val) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | neg {tick s e t} (run : Crypto.KzgFrNeg.X86_64.ScheduledExecution Crypto.KzgFrNeg.x86Instructions
      (negBase hasADX base) auth env tick s e t) : Scheduled base auth env tick s e t
  | canon {tick s e t} (v : Crypto.Kzg.FrCanonical.X86_64.Invocation (canonBase hasADX base))
      (eq : v.authority = auth) (run : Crypto.Kzg.FrCanonical.X86_64.LinkedSchedule (canonBase hasADX base)
        v.serialAuthority env tick s e t) : Scheduled base auth env tick s e t
  | flip {tick s e t} (run : LinkedSchedule (Crypto.BlsG2Uncompress.X86_64.negFamily (flipBase hasADX base))
      auth env tick s e t) : Scheduled base auth env tick s e t
  | mulQ {tick s e t} (d : Crypto.BlsG2Mul.Standard.X86_64.Resources (mulQBase hasADX base))
      (eq : d.authority = auth)
      (run : Crypto.BlsG2Mul.Standard.X86_64.ScheduledPath d.cpu
        (Crypto.BlsG2Mul.Standard.X86_64.clip d).authority env tick s e t) :
      Scheduled base auth env tick s e t
  | addQ {tick s e t} {start : Cpu} (pc : start.rip = CallSite.addQ.target hasADX base)
      (run : Crypto.BlsG2Add.X86_64.ScheduledPath start auth env tick s e t) :
      Scheduled base auth env tick s e t
  | mulPADX {tick s e t} (speed : hasADX = true)
      (run : LinkedSchedule (Crypto.BlsG1Mul.Standard.X86_64.ADX.family (ADX.mulPBase base)) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | mulPScalar {tick s e t} (speed : ¬ hasADX = true)
      (run : LinkedSchedule (Crypto.BlsG1Mul.Standard.X86_64.family (Scalar.mulPBase base)) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | addPADX {tick s e t} (speed : hasADX = true)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.ADX.family (ADX.addPBase base)) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | addPScalar {tick s e t} (speed : ¬ hasADX = true)
      (run : LinkedSchedule (Crypto.BlsG1Add.Standard.X86_64.family (Scalar.addPBase base)) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | pairing {tick s e t} {start : Cpu} (pc : start.rip = CallSite.pairing.target hasADX base)
      (run : BlsPairingCheck.X86_64.ScheduledPath start auth env tick s e t) :
      Scheduled base auth env tick s e t
  | append {tick s e t f u} (front : Scheduled base auth env tick s e t)
      (back : Scheduled base auth env (tick+e.length) t f u) :
      Scheduled base auth env tick s (e ++ f) u

structure Realized (base : Val) (auth : Authority) (sc : BorrowScope)
    (s : Cpu) (e : List Event) (t : Cpu) : Prop where
  access : Permits sc e
  run : ∀ (env : Environment sc) (tick : Nat) (m : Mem), KeepsBorrowed sc s.mem.read m.read →
    ∃ out, Scheduled base auth env tick {s with mem := m} e {t with mem := out} ∧
      KeepsBorrowed sc t.mem.read out.read

theorem Realized.append (x : Realized base auth sc s e t) (y : Realized base auth sc t f u) :
    Realized base auth sc s (e ++ f) u := by
  refine ⟨fun r h => (List.mem_append.mp h).elim (x.access r) (y.access r),?_⟩
  intro env tick m same
  obtain ⟨n,p,h⟩ := x.run env tick m same
  obtain ⟨o,q,z⟩ := y.run env (tick+e.length) n h
  exact ⟨o,.append p q,z⟩

theorem Realized.wrapper (p : Entry l arg base hasADX auth a) (rights : ScopedAuthority sc auth)
    (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Realized base auth sc s e t := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env rights
    (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
  exact ⟨out,.wrapper path,held⟩

#print axioms Realized.append
#print axioms Realized.wrapper

end Crypto.Kzg.VerifyImpl.X86_64.Stages
