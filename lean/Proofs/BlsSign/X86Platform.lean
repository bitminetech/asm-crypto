import Proofs.BlsSign.X86Ambient

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.X86_64.Stages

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
  {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}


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


theorem Through.platform (h : Through base auth g msg dst t e s)
    (p : Initial l msg dst base auth g a) (fits : l.fits)
    (d : Decided l msg base a t) (ok : BlsSkToPk.accepted (inputKey l a) = true)
    (df : t.flags.df = a.flags.df) : stablePlatform s = stablePlatform t := by
  cases h with
  | run front point =>
    have init := ((p.setup fits).initial p.entry d ok fits df front).1
    cases point with
    | finish body ret =>
      exact (stable_of_platform (worker_platform ret)).trans
        ((body.exit init).platform.trans (stable_of_platform front.keeps_platform))


theorem MulHop.platform (h : MulHop base auth s e t) : platformState t = platformState s := by
  cases h with
  | run _ _ front r => exact r.effect.platform.trans front.keeps_platform

theorem EncHop.platform (h : EncHop base auth s e t) : platformState t = platformState s := by
  cases h with
  | run front r => exact r.effect.platform.trans front.keeps_platform

theorem Serial.platform (h : Serial base auth g msg dst a e s)
    (p : Initial l msg dst base auth g a) : stablePlatform s = stablePlatform a := by
  cases h with
  | early start _ path => exact stable_of_platform (path.keeps_platform.trans start.platform)
  | stop start d ok fits hash _ path =>
    have mid := hash.platform p fits d ok (congrArg (fun v => v.2.2.2.2.2) start.platform)
    exact (stable_of_platform path.keeps_platform).trans (mid.trans (stable_of_platform start.platform))
  | success start d ok fits hash _ branch _ mul _ enc _ release =>
    have mid := hash.platform p fits d ok (congrArg (fun v => v.2.2.2.2.2) start.platform)
    have tail := release.keeps_platform.trans (enc.platform.trans (mul.platform.trans branch.keeps_platform))
    exact (stable_of_platform tail).trans (mid.trans (stable_of_platform start.platform))

#print axioms worker_platform
#print axioms Through.platform
#print axioms MulHop.platform
#print axioms EncHop.platform
#print axioms Serial.platform

end Crypto.BlsSign.X86_64.Stages
