import Proofs.Ed25519Verify.RISCV64AddPair
import Proofs.Ed25519Verify.RISCV64MulPair

namespace Crypto.Ed25519.Verify.RISCV64.Addition

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlices_disjoint)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText)
open Crypto.Ed25519.PublicKey.RISCV64.Qualified (Contained)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.Ed25519.PointAdd.RISCV64
open Crypto.ARM64.Imported (address_reconstruct)

abbrev addBase (base : Addr) := base + 0xac0#64

structure ABI (base : Addr) (root s : CPU) : Prop where
  pc : s.pc = addBase base
  sp : s.reg 2#5 = root.reg 2#5 - 720#64
  lhs : s.reg 10#5 = s.reg 2#5 + 128#64
  rhs : s.reg 11#5 = s.reg 2#5 + 256#64
  output : s.reg 12#5 = s.reg 2#5 + 384#64
  link : s.reg 1#5 = base + 338#64

structure Input (base : Addr) (root s : CPU) (scope : BorrowScope) where
  baseAligned : base.toNat % 8 = 0
  frame : RootStack root s
  text : CallerText instructions (addBase base) 502 s
  child : ∀ op, CallerText (childInstructions op) (childBase (addBase base) op) (childRegion (addBase base) op).bytes s
  coefficient : ReadArea scope s (coefficientRegion (addBase base))
  coefficientLoaded : ∀ i : Fin 32, UInt8.ofBitVec (s.mem.read8
    ((coefficientRegion (addBase base)).base + BitVec.ofNat 64 i.val)) = coefficientBytes[i.val]!
  codeContains : ∀ p, (instructionRegion (addBase base)).Contains p ∨
    (∃ op, (childRegion (addBase base) op).Contains p) ∨ (coefficientRegion (addBase base)).Contains p →
      scope.protected p
  codeApart : ∀ p, (rootFrame root).Contains p →
    ¬((instructionRegion (addBase base)).Contains p ∨
      (∃ op, (childRegion (addBase base) op).Contains p) ∨ (coefficientRegion (addBase base)).Contains p)
  leftValid : PointEncode.WellFormed (input s)
  rightValid : PointEncode.WellFormed (rightInput s)
  owned : ∀ p, (workArea root).Contains p → scope.exclusive p

theorem geometry {base root s} (a : ABI base root s) :
    stackRegion s = regionSlice (rootFrame root) 528 752 ∧
      inputRegion s = regionSlice (rootFrame root) 1408 128 ∧
      rightRegion s = regionSlice (rootFrame root) 1536 128 ∧
      outputRegion s = regionSlice (rootFrame root) 1664 128 := by
  refine ⟨(childSlice a.sp (n := 752) (by decide)).symm, ?_, ?_, ?_⟩
  · rw [show 1408 = 1280 + 128 from rfl, slotSlice a.sp, inputRegion, a.lhs]; rfl
  · rw [show 1536 = 1280 + 256 from rfl, slotSlice a.sp, rightRegion, a.rhs]; rfl
  · rw [show 1664 = 1280 + 384 from rfl, slotSlice a.sp, outputRegion, a.output]; rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
def admit {base root s scope} (a : ABI base root s) (i : Input base root s scope) : Call (addBase base) := by
  have scratch := (geometry a).1
  have lhs := (geometry a).2.1
  have rhs := (geometry a).2.2.1
  have out := (geometry a).2.2.2
  have sp : (s.reg 2#5).toNat = (root.reg 2#5).toNat - 720 := by
    rw [a.sp, BitVec.toNat_sub_of_le (by change 720 ≤ (root.reg 2#5).toNat; have := i.frame.enough; omega)]
    rfl
  let f := i.frame
  have stack : ByteArea s (stackRegion s).base 752 := scratch.symm ▸ f.slice 528 752 (by decide) (by decide) (by decide)
  have left : ByteArea s (inputRegion s).base 128 := lhs.symm ▸ f.slice 1408 128 (by decide) (by decide) (by decide)
  have right : ByteArea s (rightRegion s).base 128 := rhs.symm ▸ f.slice 1536 128 (by decide) (by decide) (by decide)
  have result : ByteArea s (outputRegion s).base 128 := out.symm ▸ f.slice 1664 128 (by decide) (by decide) (by decide)
  have inside {off len p} (fits : off + len ≤ 2000) (h : (regionSlice (rootFrame root) off len).Contains p) :
      (rootFrame root).Contains p := regionSlice_inside _ off len f.ram.noWrap fits p h
  have fixed {off : Nat} (fitting : off + 128 ≤ 2000) (p : Addr)
      (written : (regionSlice (rootFrame root) off 128).Contains p)
      (exL : ¬(inputRegion s).Contains p) (exR : ¬(rightRegion s).Contains p) :
      ¬shared (addBase base) s p := by
    rintro (code | child | l | r | coefficient)
    · exact i.codeApart p (inside fitting written) (.inl code)
    · exact i.codeApart p (inside fitting written) (.inr (.inl child))
    · exact exL l
    · exact exR r
    · exact i.codeApart p (inside fitting written) (.inr (.inr coefficient))
  refine ⟨s, a.pc, Crypto.Poly1305.RISCV64.aligned_add _ _ i.baseAligned (by decide), i.text, i.child, stack,
    by rw [sp]; have := f.enough; omega, by rw [sp]; have := f.enough; have := f.aligned; omega,
    left.ram, left.aligned, fun p h => f.readable p (inside (by decide : 1408 + 128 ≤ 2000) (lhs ▸ h)),
    right.ram, right.aligned, fun p h => f.readable p (inside (by decide : 1536 + 128 ≤ 2000) (rhs ▸ h)),
    i.coefficient.ram, i.coefficient.read, i.coefficientLoaded, result.ram, result.aligned,
    fun p h => f.writable p (inside (by decide : 1664 + 128 ≤ 2000) (out ▸ h)),
    by rw [a.link]; exact even_add (by have := i.baseAligned; omega) 338 (by decide), ?_, ?_, ?_,
    i.leftValid, i.rightValid⟩
  · intro p hit h
    have writes := inside (by decide : 528 + 752 ≤ 2000) (scratch ▸ hit)
    rcases h with code | child | l | r | coefficient
    · exact i.codeApart p writes (.inl code)
    · exact i.codeApart p writes (.inr (.inl child))
    · exact regionSlices_disjoint _ 528 752 1408 128 f.ram.noWrap (by decide)
        (by change _ ≤ 2000; decide) p ⟨scratch ▸ hit, lhs ▸ l⟩
    · exact regionSlices_disjoint _ 528 752 1536 128 f.ram.noWrap (by decide)
        (by change _ ≤ 2000; decide) p ⟨scratch ▸ hit, rhs ▸ r⟩
    · exact i.codeApart p writes (.inr (.inr coefficient))
  · intro p hit
    apply fixed (by decide : 1664 + 128 ≤ 2000) p (out ▸ hit)
    · intro found
      exact regionSlices_disjoint _ 1408 128 1664 128 f.ram.noWrap (by decide)
        (by change _ ≤ 2000; decide) p ⟨lhs ▸ found, out ▸ hit⟩
    · intro found
      exact regionSlices_disjoint _ 1536 128 1664 128 f.ram.noWrap (by decide)
        (by change _ ≤ 2000; decide) p ⟨rhs ▸ found, out ▸ hit⟩
  · rw [scratch, out]
    exact regionSlices_disjoint _ 528 752 1664 128 f.ram.noWrap (by decide) (by change _ ≤ 2000; decide)

theorem contained {base root s scope} (a : ABI base root s) (i : Input base root s scope) :
    Contained (borrow (addBase base) (admit a i).cpu) scope := by
  obtain ⟨stack, left, right, out⟩ := geometry a
  have valid : (workArea root).Valid := by
    change ((rootFrame root).base + 0#64).toNat + 1888 ≤ 2^64
    simpa only [BitVec.add_zero] using
      (i.frame.ram.offset (by decide : 0 + 1888 ≤ 2000) (by decide)).noWrap
  have own {off n p} (fit : off + n ≤ 1888) (h : (regionSlice (rootFrame root) off n).Contains p) :
      scope.exclusive p := by
    apply i.owned p
    apply regionSlice_inside (workArea root) off n valid fit p
    simpa only [workArea, regionSlice, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using h
  have writes (p : Addr) (h : (borrow (addBase base) s).exclusive p) : scope.exclusive p :=
    h.elim (fun h => own (by decide : 528 + 752 ≤ 1888) (stack ▸ h))
      (fun h => own (by decide : 1664 + 128 ≤ 1888) (out ▸ h))
  refine ⟨?_, writes⟩
  intro p h
  change (borrow (addBase base) s).protected p at h
  rcases h with (h | h | h | h | h) | h
  · exact i.codeContains p (.inl h)
  · exact i.codeContains p (.inr (.inl h))
  · exact .inr (own (by decide : 1408 + 128 ≤ 1888) (left ▸ h))
  · exact .inr (own (by decide : 1536 + 128 ≤ 1888) (right ▸ h))
  · exact i.codeContains p (.inr (.inr h))
  · exact .inr (writes p h)

end Crypto.Ed25519.Verify.RISCV64.Addition
