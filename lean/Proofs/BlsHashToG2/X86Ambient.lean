import Proofs.BlsHashToG2.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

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

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsHashToG2Point.X86_64.Stages (Policy)

theorem AffineHop.realize (r : AffineHop l base auth s e t)
    (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth) :
    Realized base c auth sc s e t := by
  cases r with
  | @run _ u _ _ _ h front run =>
    have perm := clip_rights rights (BlsG2Affine.X86_64.scope h.invoke.cpu)
    have held : BlsG2Affine.X86_64.ImageBorrow h.invoke.cpu sc :=
      ⟨fun i j hj => rights.exec _ ((h.install.codeRights i).code j hj).2.1⟩
    refine (Realized.wrapper p rights front).append ⟨run.path.rights perm,?_⟩
    intro env tick m same
    obtain ⟨out,path,keep⟩ := run.path.scheduled env perm held tick m same
    exact ⟨out,.affine h.pc path,keep⟩

theorem EncoderRun.realize {i : Fin 4} {fast : Bool}
    (r : EncoderRun l top (encodedBase base) auth i s fast e t)
    (speed : hasADX = fast) (rights : ScopedAuthority sc auth) :
    Realized base c auth sc s e t := by
  cases r with
  | @standard u e h z =>
    let small := BlsFpToBytes.X86_64.StandardCall.scope (encodedBase base) s
    have perm := clip_rights rights small
    refine ⟨z.path.borrowed_accesses perm,?_⟩
    intro env tick m same
    obtain ⟨out,path,keep⟩ := z.path.scheduled env perm
      (fun i j hj => rights.exec _ (h.install.imageRights i _
        (caller_region_contains_offset _ (h.install.imageValid i) j hj)).2.1) tick m same
    exact ⟨out,.plain speed small path,keep⟩
  | @adx u e h z =>
    let small := BlsFpToBytes.X86_64.ADX.scope (encodedBase base) s
    have perm := clip_rights rights small
    refine ⟨z.path.borrowed_accesses perm,?_⟩
    intro env tick m same
    obtain ⟨out,path,keep⟩ := z.path.scheduled env perm
      (fun i j hj => rights.exec _ (h.install.imageRights i _
        (caller_region_contains_offset _ (h.install.imageValid i) j hj)).2.1) tick m same
    exact ⟨out,.adx speed small path,keep⟩

theorem FieldHop.realize {i : Fin 4} (r : FieldHop l base auth i s e t)
    (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth) :
    Realized base c auth sc s e t := by
  cases r with
  | run front run =>
    exact (Realized.wrapper p rights front).append (run.realize rfl rights)

theorem Publish.realize (r : Publish l base auth s e t)
    (p : Entry l msg dst base hasADX auth a) (rights : ScopedAuthority sc auth) :
    Realized base c auth sc s e t := by
  cases r with
  | run x y z w ret =>
    exact ((((x.realize p rights).append (y.realize p rights)).append (z.realize p rights)).append
      (w.realize p rights)).append (Realized.wrapper p rights ret)

theorem Serial.realize (h : Serial base auth g msg dst a e s)
    (p : Initial l msg dst base auth g a)
    (k : Policy l.child (workerBase base) auth sc)
    (inc : Included c.sc sc) (witness : Environment sc) : Realized base c auth sc a e s := by
  have r := k.rights
  cases h with
  | short path => exact Realized.wrapper p.entry r path
  | stop _ hash _ path =>
    exact (hash.realize p.entry k inc witness).append (Realized.wrapper p.entry r path)
  | success _ hash _ scan affine publish =>
    exact (((hash.realize p.entry k inc witness).append (Realized.wrapper p.entry r scan)).append
      (affine.realize p.entry r)).append (publish.realize p.entry r)

#print axioms AffineHop.realize
#print axioms EncoderRun.realize
#print axioms FieldHop.realize
#print axioms Publish.realize
#print axioms Serial.realize

end Crypto.BlsHashToG2.X86_64.Stages
