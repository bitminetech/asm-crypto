import Proofs.KzgVerifyImpl.X86Schedule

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

theorem Journey.realize (h : Journey base auth s e t) (p : Entry l arg base hasADX auth a)
    (rights : ScopedAuthority sc auth) (images : Images base sc) :
    Realized base auth sc s e t := by
  induction h with
  | wrapper r => exact Realized.wrapper p rights r
  | neg r =>
    have access := r.borrowed_accesses rights
    refine ⟨access,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.scheduled env access images.neg tick m same
    exact ⟨out,.neg run,held⟩
  | @canon s t e v cpu allowed r =>
    obtain ⟨_,_,_,path,rfl,rfl⟩ := r
    subst s auth
    have small : ScopedAuthority sc v.serialAuthority :=
      ⟨fun q z => rights.read q z.1,fun q z => rights.write q z.1,fun q z => rights.exec q z.1⟩
    refine ⟨path.linked.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := path.linked.scheduled env small images.canon tick m same
    exact ⟨out,.canon v rfl run,held⟩
  | mulP r =>
    unfold MulPPath at r
    split at r <;> rename_i speed
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,run,held⟩ := r.scheduled env rights (images.mulPADX speed) tick m same
      exact ⟨out,.mulPADX speed run,held⟩
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,run,held⟩ := r.scheduled env rights (images.mulPScalar speed) tick m same
      exact ⟨out,.mulPScalar speed run,held⟩
  | addP r =>
    unfold AddPPath at r
    split at r <;> rename_i speed
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,run,held⟩ := r.scheduled env rights (images.addPADX speed) tick m same
      exact ⟨out,.addPADX speed run,held⟩
    · refine ⟨r.borrowed_accesses rights,?_⟩
      intro env tick m same
      obtain ⟨out,run,held⟩ := r.scheduled env rights (images.addPScalar speed) tick m same
      exact ⟨out,.addPScalar speed run,held⟩
  | flip r =>
    refine ⟨r.borrowed_accesses rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.scheduled env rights images.flip tick m same
    exact ⟨out,.flip run,held⟩
  | mulQ r =>
    obtain ⟨d,rfl,rfl,child⟩ := r
    have fit := BlsG2Mul.Standard.X86_64.clip_subset d
    have small : ScopedAuthority sc (BlsG2Mul.Standard.X86_64.clip d).authority :=
      ⟨fun q z => rights.read q (fit.read q z),fun q z => rights.write q (fit.write q z),
        fun q z => rights.exec q (fit.exec q z)⟩
    have code : BlsG2Mul.Standard.X86_64.ImageBorrow d.cpu sc :=
      ⟨fun i j h => rights.exec _ (d.executeCode i j h).2⟩
    refine ⟨child.rights small,?_⟩
    intro env tick m same
    obtain ⟨out,path,held⟩ := child.scheduled env small code tick m same
    exact ⟨out,.mulQ d rfl path,held⟩
  | addQ pc r =>
    refine ⟨r.rights rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.scheduled env rights (images.addQ _ pc) tick m same
    exact ⟨out,.addQ pc run,held⟩
  | pairing pc r _ =>
    refine ⟨r.rights rights,?_⟩
    intro env tick m same
    obtain ⟨out,run,held⟩ := r.scheduled env rights (images.pairing _ pc) tick m same
    exact ⟨out,.pairing pc run,held⟩
  | append _ _ x y => exact x.append y

#print axioms Journey.realize

end Crypto.Kzg.VerifyImpl.X86_64.Stages
