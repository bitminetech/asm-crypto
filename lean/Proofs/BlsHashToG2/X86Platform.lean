import Proofs.BlsHashToG2.X86Ambient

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


open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsXmd.X86_64 (stable_of_platform)

theorem worker_platform (h : BlsHashToG2Point.X86_64.Stages.Path l.child base top auth s e t) :
    platformState t = platformState s := by
  induction h with
  | wrapper _ r => exact r.keeps_platform
  | child _ r => exact r.resumed.platform
  | append _ _ x y => exact y.trans x

theorem Through.platform (h : Through base auth g msg dst a e s)
    (p : Initial l msg dst base auth g a) (fits : l.fits) :
    stablePlatform s = stablePlatform a := by
  cases h with
  | run front point =>
    have init := ((p.setup fits).initial p.entry fits front).1
    cases point with
    | finish body ret =>
      exact (stable_of_platform (worker_platform ret)).trans
        ((body.exit init).platform.trans (stable_of_platform front.keeps_platform))

theorem AffineHop.platform (h : AffineHop l base auth s e t) :
    platformState t = platformState s := by
  cases h with
  | run front r => exact r.result.platform.trans front.keeps_platform

omit [FeatureProfile] in
theorem EncoderRun.platform {i : Fin 4} {fast : Bool}
    (r : EncoderRun l top base auth i s fast e t) : platformState t = platformState s := by
  cases r with
  | standard z => exact z.path.keeps_platform
  | adx z => exact z.path.keeps_platform

theorem FieldHop.platform {i : Fin 4} (h : FieldHop l base auth i s e t) :
    platformState t = platformState s := by
  cases h with
  | run front r => exact r.platform.trans front.keeps_platform

theorem Publish.platform (h : Publish l base auth s e t) : platformState t = platformState s := by
  cases h with
  | run x y z w ret =>
    exact ret.keeps_platform.trans
      (w.platform.trans (z.platform.trans (y.platform.trans x.platform)))

theorem Serial.platform (h : Serial base auth g msg dst a e s)
    (p : Initial l msg dst base auth g a) : stablePlatform s = stablePlatform a := by
  cases h with
  | short path => exact stable_of_platform path.keeps_platform
  | stop fits hash _ path =>
    exact (stable_of_platform path.keeps_platform).trans (hash.platform p fits)
  | success fits hash _ scan affine publish =>
    exact (stable_of_platform (publish.platform.trans (affine.platform.trans scan.keeps_platform))).trans
      (hash.platform p fits)

#print axioms worker_platform
#print axioms Through.platform
#print axioms AffineHop.platform
#print axioms EncoderRun.platform
#print axioms FieldHop.platform
#print axioms Publish.platform
#print axioms Serial.platform

end Crypto.BlsHashToG2.X86_64.Stages
