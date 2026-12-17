import Proofs.BlsG2Uncompress.PointMemory
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 3600000
namespace Crypto.BlsG2Uncompress

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion readPoint)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords words_agree slice slice_valid slice_inside slices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsG1Uncompress.ARM64 (copied_field)
open EthLib.Base.ByteOrder (toLE)

attribute [local irreducible] writeWords in
theorem infinity_stores_outside (m : Memory) (out src p : Word) (ok : (pointRegion out).Valid)
    (outside : ¬(pointRegion out).Contains p) : (infinityStores m out src).cells p = m.cells p := by
  have keep (a : Memory) (off n : Nat) (fits : off + 8*n ≤ 288) (pos : 0 < n) (value : Nat → Word) :
      (writeWords a (out + BitVec.ofNat 64 off) value n).cells p = a.cells p := by
    have fit : off + 8*n ≤ (pointRegion out).bytes := fits
    have valid := slice_valid _ off (8*n) ok fit (by omega)
    apply writeWords_outside
    exact caller_outside_delta _ valid p (fun h =>
      outside (slice_inside _ off (8*n) ok fit (by omega) p h))
  let x := copyWords m out src 6
  let xh := writeWords x (out + 48#64) (fun _ => 0#64) 6
  let y := copyWords xh (out + 96#64) src 6
  have first : x.cells p = m.cells p := by
    have eq := keep m 0 6 (by decide) (by decide) (fun i => m.read64 (src + BitVec.ofNat 64 (8 * i)))
    rw [BitVec.add_zero] at eq
    exact eq
  have second : xh.cells p = x.cells p := keep x 48 6 (by decide) (by decide) (fun _ => 0#64)
  have third : y.cells p = xh.cells p :=
    keep xh 96 6 (by decide) (by decide) (fun i => xh.read64 (src + BitVec.ofNat 64 (8 * i)))
  have last : (infinityStores m out src).cells p = y.cells p :=
    keep y 144 18 (by decide) (by decide) (fun _ => 0#64)
  exact last.trans (third.trans (second.trans first))

#print axioms infinity_stores_outside

end Crypto.BlsG2Uncompress
