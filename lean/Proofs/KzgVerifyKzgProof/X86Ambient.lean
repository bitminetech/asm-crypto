import Proofs.KzgVerifyKzgProof.X86Schedule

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
  | scalar c which w r =>
    have small : ScopedAuthority sc (Crypto.Kzg.BlobToPoly.X86_64.Parser.projected w).authority :=
      ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
    refine ⟨r.path.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨n,path,held⟩ := r.path.scheduled env small (images.scalar c which) tick m same
    exact ⟨n,.scalar c which w path,held⟩
  | worker _ entry path =>
    have r := path.realize entry rights images.worker
    refine ⟨r.access,?_⟩
    intro env tick m same
    obtain ⟨n,run,held⟩ := r.run env tick m same
    exact ⟨n,.worker run,held⟩
  | append _ _ i j => exact i.append j

#print axioms Journey.realize

end Crypto.Kzg.VerifyKzgProof.X86_64.Stages
