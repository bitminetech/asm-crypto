import Proofs.KzgValidateG1.X86Route
import Proofs.KzgValidateG1.X86Infinity
import Proofs.KzgValidateG1.X86Finish

set_option maxRecDepth 24000
set_option maxHeartbeats 8000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.KzgValidateG1.Image (x86OneDelta)
open Crypto.X86_64 (byteView DataByte Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (observations CodeAuthority)
open Crypto.BlsG1Uncompress.X86_64 (callerPoint callerEncoded linkedLiteral zeroCode zero_grants)
open Crypto.BlsG1Uncompress.ARM64 (imageLiteralWords words_of_same_cells)
open Crypto.BlsKeyValidatePoint.X86_64 (parserBase byteView_cells)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion slice slice_valid slice_inside slices_disjoint)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def oneArea (base : Val) : Region :=
  copiedRegion (base + BitVec.ofInt 64 x86OneDelta) 6

theorem literal_location (adx : Bool) (base : Val) :
    linkedLiteral adx (parserBase (pointBase base)) .one = oneArea base := by
  simp only [linkedLiteral, parserBase, pointBase, oneArea, copiedRegion]
  apply congrArg (fun a => Region.mk a 48)
  rw [BitVec.add_assoc, BitVec.add_assoc]
  rfl

private theorem word_mem (region : Region) (valid : region.Valid)
    (p : Val) (i : Nat) (fits : 8 * i + 8 ≤ region.bytes)
    (hit : DataByte ⟨flag, region.base + BitVec.ofNat 64 (8 * i), 8⟩ p) : region.Contains p := by
  obtain ⟨j, bound, rfl⟩ := hit
  change j < 8 at bound
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset region valid _ (by omega)

structure Written (s initial t : Cpu) : Prop where
  result : callerPoint s t = infinityPoint
  status : t.regs.get .rax = 0
  stack : t.regs.get .rsp = s.regs.get .rsp - 56#64
  live : t.ms = none
  frame : ∀ p, ¬(output s).Contains p → t.mem.read p = initial.mem.read p

def writesTrace (t : Cpu) : List Event :=
  let a := execute OneSite.infinityX.code t
  let b := execute OneSite.infinityY.code a
  observations OneSite.infinityX.code t ++ observations OneSite.infinityY.code a ++
    observations infinitySuffix b

theorem infinity_output {adx base s t actual} (r : Resources adx base s actual)
    (front : LinkedReplay (family adx base) (authority adx base s actual) s (frontTrace base s) t)
    (facts : Routed base s t) (yes : isInfinity (callerEncoded s)) :
    ∃ out, LinkedReplay (family adx base) (authority adx base s actual) t (writesTrace t) out ∧
      out.rip = base + 242#64 ∧ Written s t out := by
  let ambient := authority adx base s actual
  let restricted : Authority := { ambient with writable := fun p => ambient.writable p ∧ (output s).Contains p }
  have code : CodeAuthority (bytes adx) base restricted :=
    ⟨r.wrapper.code.code, fun p x w => r.wrapper.code.separate p x w.1⟩
  let source := oneArea base
  have constValid : source.Valid := by
    change (oneArea base).Valid
    rw [← literal_location adx]
    exact r.parser.literalValid .one
  have mapped (p : Val) (hit : source.Contains p) :
      BlsKeyValidatePoint.X86_64.literalAt adx (pointBase base) p :=
    .inl ⟨.one, (literal_location adx base).symm ▸ hit⟩
  have read (i : Nat) (bound : i < 6) (p : Val)
      (hit : DataByte ⟨false, source.base + BitVec.ofNat 64 (8 * i), 8⟩ p) :
      canonical p = true ∧ restricted.readable p := by
    have inSource := word_mem source constValid p i (by change 8 * i + 8 ≤ 48; omega) hit
    have owns : readAt adx base s p := .inr (.inr (.inr (mapped p inSource)))
    exact ⟨r.canonical p owns.protected, r.read p owns, owns.protected⟩
  have xPC : t.rip = base + BitVec.ofNat 64 OneSite.infinityX.offset := by rw [facts.pc, if_pos yes]; rfl
  let a := execute OneSite.infinityX.code t
  let b := execute OneSite.infinityY.code a
  let z := execute zeroCode b
  let out := execute infinitySuffix b
  have fx := one_replay_frame .infinityX base t facts.live xPC
  have yPC : a.rip = base + BitVec.ofNat 64 OneSite.infinityY.offset := by
    rw [fx.2.2.2, xPC, BitVec.add_assoc]; rfl
  have fy := one_replay_frame .infinityY base a fx.2.2.1 yPC
  have zPC : b.rip = base + 189#64 := by rw [fy.2.2.2, yPC, BitVec.add_assoc]; rfl
  have aOut : a.regs.get .rbp = s.regs.get .rsi := fx.2.1.trans facts.output
  have bOut : b.regs.get .rbp = s.regs.get .rsi := fy.2.1.trans aOut
  have dest (off : Nat) (f : off + 48 ≤ 144) :
      (copiedRegion (s.regs.get .rsi + BitVec.ofNat 64 off) 6).Valid :=
    slice_valid (output s) off 48 r.outputValid f (by decide)
  have write (off : Nat) (f : off + 48 ≤ 144) (i : Nat) (bound : i < 6) (p : Val)
      (hit : DataByte ⟨true, s.regs.get .rsi + BitVec.ofNat 64 off + BitVec.ofNat 64 (8 * i), 8⟩ p) :
      canonical p = true ∧ restricted.writable p := by
    have hx := word_mem (slice (output s) off 48) (dest off f) p i (by change 8 * i + 8 ≤ 48; omega) hit
    have w : (output s).Contains p := slice_inside _ _ _ r.outputValid f (by decide) p hx
    exact ⟨r.canonical p (.inr (.inr w)), ⟨r.write p (.inr w), .inr w⟩, w⟩
  have codeT := front.keeps_code ⟨r.wrapper.code.code, r.wrapper.code.separate⟩ r.ownCode
  have writeX i h p (hit : DataByte ⟨true, OneSite.infinityX.destination t + BitVec.ofNat 64 (8 * i), 8⟩ p) := by
    apply write 0 (by decide) i h p
    simpa only [OneSite.destination, facts.output, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using hit
  obtain ⟨_, runX, seenX, codeA⟩ := one_linked .infinityX t xPC codeT code facts.live
    (one_grants adx .infinityX base _ t facts.live xPC read writeX)
  have writeY i h p (hit : DataByte ⟨true, OneSite.infinityY.destination a + BitVec.ofNat 64 (8 * i), 8⟩ p) := by
    apply write 48 (by decide) i h p
    simpa only [OneSite.destination, aOut, BitVec.ofNat_eq_ofNat] using hit
  obtain ⟨_, runY, seenY, codeB⟩ := one_linked .infinityY a yPC codeA code fx.2.2.1
    (one_grants adx .infinityY base _ a fx.2.2.1 yPC read writeY)
  have writeZ i h p (hit : DataByte ⟨true, b.regs.get .rbp + 96#64 + BitVec.ofNat 64 (8 * i), 8⟩ p) := by
    apply write 96 (by decide) i h p
    rw [bOut] at hit
    exact hit
  obtain ⟨runZ, ret, mem, pc, sp, live⟩ := zero_link b zPC codeB code fy.2.2.1
    (zero_grants _ b fy.2.2.1 writeZ)
  have sep (off : Nat) (fits : off + 48 ≤ 144) (p : Val)
      (hit : (slice (output s) off 48).Contains p) (lit : source.Contains p) : False :=
    r.separated p (.inr (slice_inside _ _ _ r.outputValid fits (by decide) p hit))
      (.inr (.inl (mapped p lit)))
  have distinct (x y : Nat) (gap : x + 48 ≤ y) (fits : y + 48 ≤ 144)
      (p : Val) (hx : (slice (output s) x 48).Contains p) (hy : (slice (output s) y 48).Contains p) : False :=
    slices_disjoint _ _ _ _ _ r.outputValid gap fits (by decide) (by decide) p ⟨hx, hy⟩
  have xArea : (copiedRegion (t.regs.get .rbp) 6) = slice (output s) 0 48 := by
    simp [facts.output, copiedRegion, slice, output]
  have yArea : (copiedRegion (t.regs.get .rbp + 48#64) 6) = slice (output s) 48 48 := by
    simp [facts.output, copiedRegion, slice, output]
  have zArea : (copiedRegion (t.regs.get .rbp + 96#64) 6) = slice (output s) 96 48 := by
    simp [facts.output, copiedRegion, slice, output]
  have values := infinity_store_values base t facts.live xPC constValid
    (xArea.symm ▸ (dest 0 (by decide))) (yArea.symm ▸ (dest 48 (by decide))) (zArea.symm ▸ (dest 96 (by decide)))
    (fun p x => sep 0 (by decide) p (xArea ▸ x.1) x.2)
    (fun p x => sep 48 (by decide) p (yArea ▸ x.1) x.2)
    (fun p h x => sep 0 (by decide) p (xArea ▸ x) h)
    (fun p x y => distinct 0 48 (by decide) (by decide) p
      (xArea ▸ (show (copiedRegion (t.regs.get .rbp) 6).Contains p from x)) (yArea ▸ y))
    (fun p x z => distinct 0 96 (by decide) (by decide) p
      (xArea ▸ (show (copiedRegion (t.regs.get .rbp) 6).Contains p from x)) (zArea ▸ z))
    (fun p y z => distinct 48 96 (by decide) (by decide) p
      (yArea ▸ (show (copiedRegion (t.regs.get .rbp + 48#64) 6).Contains p from y)) (zArea ▸ z))
  have readOne : (readWords (byteView t.mem) source.base).bytes = nativeOne := by
    have fixed (p : Val) (hit : source.Contains p) : (byteView t.mem).cells p = (byteView s.mem).cells p :=
      byteView_cells (front.keeps_unwritable p (fun h => r.separated p h.2 (.inr (.inl (mapped p hit)))))
    rw [words_of_same_cells source constValid (by change 48 ≤ 48; decide) fixed]
    have expected := r.parser.words .one
    rw [literal_location] at expected
    change readWords (byteView s.mem) (oneArea base).base = _ at expected
    rw [expected]
    decide +kernel
  have xValue := values.1.trans readOne
  have yValue := values.2.1.trans readOne
  have zValue := values.2.2
  have point : callerPoint s out = infinityPoint := by
    have equalOut : out.mem = z.mem := mem
    unfold callerPoint infinityPoint
    rw [equalOut, ← facts.output, xValue, yValue, zValue]
  have run : LinkedReplay (family adx base) restricted t (writesTrace t) out := by
    unfold writesTrace
    exact ((seenX ▸ runX).append (seenY ▸ runY)).append runZ
  exact ⟨out, BlsKeyValidatePoint.X86_64.weaken run (fun _ h => h) (fun _ h => h.1) (fun _ h => h),
    pc, ⟨point, ret, sp.trans (fy.1.trans (fx.1.trans facts.stack)), live,
      fun p off => run.keeps_unwritable p (fun h => off h.2)⟩⟩

end Crypto.KzgValidateG1.X86_64
