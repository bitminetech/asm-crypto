import Proofs.KzgVerifyImpl.X86Ambient
import Proofs.KzgVerifyKzgProof.X86Serial

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyKzgProof.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsXmd.X86_64 (rd)
open X86
open Crypto.X86_64 (byteView)
open Crypto.ChaCha20.X86_64 (execute)

variable {v : Input} {l : Layout} {a s t : Cpu} {base : Val} {k : Stack}

open Crypto.Baseline (Authority)
open Crypto.X86_64 (Event DataByte)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.KzgVerifyKzgProof.Image

variable {b : Cpu} {fast : Bool} {auth right : Authority}

variable {c : Phase}

open Wrapper (callPC returnPC delta target call callPush)

open Crypto.Baseline (BorrowScope KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
variable {sc : BorrowScope} {u : Cpu} {e f : List Event}


structure Images (base : Val) (sc : BorrowScope) : Prop where
  point : ∀ c : Phase, c.point → Crypto.Kzg.VerifyImpl.X86_64.Stages.Held (KzgValidateG1.X86_64.family hasADX (target c hasADX base)) sc
  scalar : ∀ c : Phase, c.scalar → ∀ r : Crypto.Kzg.FrFromBytes.X86_64.Image, ∀ j < byteLength r.bytes,
    sc.protected (Crypto.Kzg.FrFromBytes.X86_64.Image.address (target c hasADX base) r + BitVec.ofNat 64 j)
  worker : Crypto.Kzg.VerifyImpl.X86_64.Stages.Images (target .verify hasADX base) sc

inductive Scheduled (base : Val) (auth : Authority)
    {sc : BorrowScope} (env : Environment sc) : Nat → Cpu → List Event → Cpu → Prop where
  | wrapper {tick s e t} (run : LinkedSchedule (profileWrapperFamily hasADX base) auth env tick s e t) :
      Scheduled base auth env tick s e t
  | point {tick s e t} (c : Phase) (which : c.point) (initial : Cpu)
      (run : LinkedSchedule (KzgValidateG1.X86_64.family hasADX (target c hasADX base))
        (KzgValidateG1.X86_64.authority hasADX (target c hasADX base) initial auth) env tick s e t) :
      Scheduled base auth env tick s e t
  | scalar {tick s e t} (c : Phase) (which : c.scalar) {initial : Cpu}
      (w : Crypto.Kzg.BlobToPoly.X86_64.Parser.Passing (target c hasADX base) initial auth)
      (run : Crypto.Kzg.FrFromBytes.X86_64.LinkedSchedule (target c hasADX base) (Crypto.Kzg.BlobToPoly.X86_64.Parser.projected w).authority env tick s e t) :
      Scheduled base auth env tick s e t
  | worker {tick s e t} (run : Crypto.Kzg.VerifyImpl.X86_64.Stages.Scheduled (target .verify hasADX base) auth env tick s e t) :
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

theorem Realized.wrapper (p : Entry l v base hasADX auth a) (rights : ScopedAuthority sc auth)
    (run : LinkedReplay (profileWrapperFamily hasADX base) auth s e t) : Realized base auth sc s e t := by
  refine ⟨run.borrowed_accesses rights,?_⟩
  intro env tick m same
  obtain ⟨out,path,held⟩ := run.scheduled env rights
    (fun _ j hj => rights.exec _ (p.code.code j hj).2) tick m same
  exact ⟨out,.wrapper path,held⟩

#print axioms Realized.append
#print axioms Realized.wrapper

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
