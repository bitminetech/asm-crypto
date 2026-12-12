import Proofs.Ed25519Sign.RISCV64RootExpand
import Proofs.Ed25519Sign.RISCV64Multiply
import Proofs.Ed25519Sign.RISCV64Encode

namespace Crypto.Ed25519.Sign.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X25519.Add.RISCV64 (memoryWords)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Environment Run MultiplierText EncoderText)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def Multiply.advanceText {base root scope : _} {env : Environment scope} {tick m s events next out}
    (image : MultiplierText (Multiply.mulBase base) s)
    (ran : Run env tick m s events next out) (owner : Owned scope events)
    (layout : Multiply.Layout base root scope) : MultiplierText (Multiply.mulBase base) out := by
  have coef (p : Addr) (h : (PointMul.RISCV64.coefficientRegion (Multiply.mulBase base)).Contains p) :
      scope.shared p := layout.coefficient p h
  exact ⟨RISCV64.advanceText ran owner layout.separate image.text (fun p h => layout.linked p (.inl h)),
    RISCV64.advanceText ran owner layout.separate image.add (fun p h => layout.linked p (.inr (.inl h))),
    RISCV64.advanceText ran owner layout.separate image.double (fun p h => layout.linked p (.inr (.inr (.inl h)))),
    fun op => RISCV64.advanceText ran owner layout.separate (image.addField op)
      (fun p h => layout.linked p (.inr (.inr (.inr (.inl ⟨op, by cases op <;> exact h⟩))))),
    fun op => RISCV64.advanceText ran owner layout.separate (image.doubleField op)
      (fun p h => layout.linked p (.inr (.inr (.inr (.inr ⟨op, by cases op <;> exact h⟩))))),
    image.coefficient,
    fun p h => ran.keepsReadable (.inl (coef p h)) (image.coefficientRead p h),
    fun i => (congrArg UInt8.ofBitVec (sharedByte ran owner layout.separate (coef _
      (caller_region_contains_offset _ image.coefficient.noWrap i.val i.isLt)))).trans (image.coefficientLoaded i)⟩

def Encode.advanceText {base root scope : _} {env : Environment scope} {tick m s events next out}
    (image : EncoderText (Encode.encodeBase base) s)
    (ran : Run env tick m s events next out) (owner : Owned scope events)
    (layout : Encode.Layout base root scope) : EncoderText (Encode.encodeBase base) out := by
  have exp (p : Addr) (h : (PointEncode.RISCV64.exponentRegion (Encode.encodeBase base)).Contains p) :
      scope.shared p := layout.code p (.inr (.inr (.inr (.inr h))))
  have multiplyAddress : PointEncode.RISCV64.multiplyBase (Encode.encodeBase base) =
      (FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (Encode.encodeBase base))).base := by
    change Encode.encodeBase base + 1152#64 = (Encode.encodeBase base + 752#64) + 400#64
    bv_omega
  have multiplyInside (p : Addr)
      (h : (⟨PointEncode.RISCV64.multiplyBase (Encode.encodeBase base), 670⟩ : Region).Contains p) :
      scope.shared p := by
    apply layout.code p
    apply Or.inr
    apply Or.inr
    apply Or.inl
    change (⟨(FePow.RISCV64.multiplierRegion (PointEncode.RISCV64.powerBase (Encode.encodeBase base))).base, 670⟩ :
      Region).Contains p
    rwa [← multiplyAddress]
  refine ⟨RISCV64.advanceText ran owner layout.separate image.text (fun p h => layout.code p (.inl h)),
    RISCV64.advanceText ran owner layout.separate image.power (fun p h => layout.code p (.inr (.inl h))),
    RISCV64.advanceText ran owner layout.separate image.multiply multiplyInside,
    RISCV64.advanceText ran owner layout.separate image.freeze (fun p h => layout.code p (.inr (.inr (.inr (.inl h))))),
    image.exponent, image.exponentAligned,
    fun p h => ran.keepsReadable (.inl (exp p h)) (image.exponentRead p h), ?_⟩
  let addr := (PointEncode.RISCV64.exponentRegion (Encode.encodeBase base)).base
  have word (k : Nat) (h : k ≤ 24) :
      out.mem.read64 (addr + BitVec.ofNat 64 k) = s.mem.read64 (addr + BitVec.ofNat 64 k) := by
    apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact ran.keepsShared owner layout.separate (exp _
      (caller_region_contains_offset _ image.exponent.noWrap (k + j.val) (by change k + j.val < 32; have := j.isLt; omega)))
  have val : memoryWords out addr = memoryWords s addr := by
    unfold memoryWords
    rw [show out.mem.read64 addr = s.mem.read64 addr by simpa only [BitVec.add_zero] using word 0 (by decide),
      show out.mem.read64 (addr + 8) = s.mem.read64 (addr + 8) from word 8 (by decide),
      show out.mem.read64 (addr + 16) = s.mem.read64 (addr + 16) from word 16 (by decide),
      show out.mem.read64 (addr + 24) = s.mem.read64 (addr + 24) from word 24 (by decide)]
  exact (congrArg (fun x => x.bytes) val).trans image.literal

end Crypto.Ed25519.Sign.RISCV64
