import Proofs.KzgVerifyBlobKzgProof.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages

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
open Crypto.KzgVerifyBlobKzgProof.Image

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



omit [FeatureProfile] in
theorem SubAuthority.restrict {parent child : Authority} (h : SubAuthority child parent)
    (p : ScopedAuthority sc parent) : ScopedAuthority sc child :=
  ⟨fun q hq => p.read q (h.read q hq),fun q hq => p.write q (h.write q hq),
    fun q hq => p.exec q (h.exec q hq)⟩

def inert (sc : BorrowScope) : Environment sc where
  memory := fun _ s => s.mem
  event := fun _ _ => ⟨fun _ => False, fun _ => False, fun _ => False, fun _ => False⟩
  keeps := fun _ _ _ _ => rfl
  permitted := fun _ _ => ⟨fun _ _ h => h, fun _ _ h => h, fun _ _ h => h, fun _ _ h => h⟩

theorem Journey.realize (h : Journey base auth s e t) (p : Entry l v base hasADX auth a)
    (rights : ScopedAuthority sc auth) (images : Images base sc) :
    Realized base auth sc s e t := by
  induction h with
  | wrapper r => exact Realized.wrapper p rights r
  | @point s t' out c which r =>
    have small : ScopedAuthority sc (KzgValidateG1.X86_64.authority hasADX (target c hasADX base) s auth) :=
      ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
    refine ⟨r.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨n,path,held⟩ := r.scheduled env small (images.point c which) tick m same
    exact ⟨n,.point c which s path,held⟩
  | parse r =>
    cases r with
    | pass c sub h =>
      have smaller := sub.restrict rights
      refine ⟨h.path.borrowed_accesses smaller,?_⟩
      intro env tick m same
      obtain ⟨n,path,held⟩ := h.path.scheduled env smaller images.parse tick m same
      exact ⟨n,.parse c.authority sub path,held⟩
  | hash r =>
    cases r with
    | pass img c sub h =>
      have smaller := sub.restrict rights
      have wide : Crypto.Kzg.Challenge.X86_64.Parent c sc :=
        ⟨fun q hq => smaller.read q (c.readable q hq),fun q hq => smaller.write q (c.writable q hq)⟩
      obtain ⟨_,_,_,access⟩ := h.scheduled wide (inert sc) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
      refine ⟨access,?_⟩
      intro env tick m same
      obtain ⟨n,path,held,_⟩ := h.scheduled wide env tick m same
      exact ⟨n,.hash img path,held⟩
  | evaluate r =>
    cases r with
    | pass child pc sub h =>
      rename_i src dst trace
      have smaller := sub.restrict rights
      refine ⟨h.permitted smaller,?_⟩
      intro env tick m same
      have code : Crypto.Kzg.Evaluate.X86_64.CodeHeld hasADX src.rip sc := by rw [pc]; exact images.evaluate
      obtain ⟨n,path,held⟩ := h.scheduled env smaller code tick m same
      exact ⟨n,.evaluate _ pc rfl sub path,held⟩
  | worker _ entry path =>
    have r := path.realize entry rights images.worker
    refine ⟨r.access,?_⟩
    intro env tick m same
    obtain ⟨n,run,held⟩ := r.run env tick m same
    exact ⟨n,.worker run,held⟩
  | append _ _ i j => exact i.append j

#print axioms SubAuthority.restrict
#print axioms Journey.realize

end Crypto.Kzg.VerifyBlobKzgProof.X86_64.Stages
