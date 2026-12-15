import Proofs.Secp256k1ECDH.X86AffineMemory

namespace Crypto.Secp256k1.ECDH.X86_64
open Crypto.Secp256k1.PublicKey (valid generator)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.ModMul.X86_64 (readLimbs)

set_option maxRecDepth 23000
set_option maxHeartbeats 2100000

private theorem read_view (m : Mem) (p : Val) : readLimbs m p =
    Crypto.P256.ModAdd.ARM64.readLimbs (byteView m) p := by
  simp only [readLimbs, Crypto.P256.ModAdd.ARM64.readLimbs, byteView_read64]

/-- The affine callee sees the original pinned modulus, inverse, unit and exponent. -/
theorem affine_table_values {base : Val} {a : Authority} {s t : Cpu} {q : PointMul.Point}
    [Prefix s] (c : Entry base a s) (place : Placement base a s) (lit : TableValues base s)
    (yes : valid (inputValue s) = true) (r : PointMul.X86_64.Result (mulEntered s) t q) :
    (readLimbs (affineEntered t).mem (PointAffine.X86_64.modulusTable (affineBase base)).base).value = PointAffine.prime ∧
    ((affineEntered t).mem.readSize .q ((PointAffine.X86_64.modulusTable (affineBase base)).base + 32#64)).toNat = 0xd838091dd2253531 ∧
    (readLimbs (affineEntered t).mem ((PointAffine.X86_64.modulusTable (affineBase base)).base + 40#64)).value =
      Crypto.P256.ModPow.encodeMont PointAffine.prime 1 ∧
    (readLimbs (affineEntered t).mem (PointAffine.X86_64.exponentTable (affineBase base)).base).value = PointAffine.exponent := by
  have same (p : Val) (holds : (constants base).Contains p) :
      (byteView (affineEntered t).mem).cells p = (byteView s.mem).cells p :=
    affine_entry_outside c place yes r p (fun hit => c.frameTable p ⟨hit, holds⟩)
  have asRead (off : Nat) (fit : off + 32 ≤ 400) := read_limbs_on c.tableRead.valid same off fit
  have prime := asRead 0 (by decide)
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at prime
  have inv := read_word_on c.tableRead.valid same 32 (by change 40 ≤ 400; decide)
  have tables := affine_tables base
  have modulus : (PointAffine.X86_64.modulusTable (affineBase base)).base = (constants base).base := by
    rw [tables.1]
    simp [Crypto.HMACSHA256.regionSlice]
  have exponent : (PointAffine.X86_64.exponentTable (affineBase base)).base = (constants base).base + 336#64 := by
    rw [tables.2]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [read_view, modulus, prime]
    exact lit.prime
  · rw [modulus, byteView_read64, inv, ← byteView_read64]
    exact lit.inverse
  · rw [read_view, modulus, asRead 40 (by decide), lit.unit]
    decide +kernel
  · rw [read_view, exponent, asRead 336 (by decide)]
    exact lit.exponent

end Crypto.Secp256k1.ECDH.X86_64
