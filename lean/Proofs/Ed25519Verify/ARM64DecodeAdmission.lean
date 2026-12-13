import Proofs.Ed25519Verify.ARM64RootMemory
import Proofs.X25519Invert.ARM64Accumulator

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Imported hiding callerOutput
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint stackRegion_valid)
open Crypto.Ed25519.PointDecode.ARM64 hiding program savedArea
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FePow.ARM64 (fieldAt productArea)

structure DecoderImages (base : BitVec 64) (m : Arm64.Memory) (text : Region) : Prop where
  textValid : text.Valid
  loaded : ∀ r, (imageAt base r).CodeLoaded m
  code : ∀ r i, i < (imageAt base r).code.length →
    text.Contains ((imageAt base r).base + BitVec.ofNat 64 i)
  multiply : ∀ p, (Crypto.Ed25519.FeMul.ARM64.imageRegion (childBase base .mul)).Contains p → text.Contains p
  add : ∀ p, (Crypto.Ed25519.Add.ARM64.Standard.imageRegion (childBase base .add)).Contains p → text.Contains p
  subtract : ∀ p, (Crypto.Ed25519.Sub.ARM64.Standard.imageRegion (childBase base .sub)).Contains p → text.Contains p
  freeze : ∀ p, (Crypto.Ed25519.Freeze.ARM64.Standard.imageRegion (childBase base .freeze)).Contains p → text.Contains p
  power : ∀ p, (Crypto.Ed25519.FePow.ARM64.wrapperArea (childBase base .pow)).Contains p → text.Contains p
  product : ∀ p, (productArea (childBase base .pow)).Contains p → text.Contains p
  literal : ∀ off, LiteralSlot off → ∀ p, (literalField base off).Contains p → text.Contains p
  literalFit : ∀ off, LiteralSlot off → (literalField base off).Valid
  literalRead : ∀ p, text.Contains p → m.canRead p 1 = true
  literalValue : ∀ (s : State), s.mem = m → ∀ off, LiteralSlot off →
    fieldAt s (literalField base off).base = literalEncoding off
  childFit : ∀ r, (⟨(imageAt base r).base, (imageAt base r).code.length⟩ : Region).Valid

open Crypto.Ed25519.FePow.ARM64 (stackArea)
set_option maxRecDepth 15000 in
set_option maxHeartbeats 6000000 in
theorem decoder_geometry {base root : BitVec 64} {s : State} {text : Region}
    (depth : s.sp = root - 704#64) (stack : Stack root s.mem)
    (out : s.readReg64 .x1 = s.sp) (aligned : base.toNat % 8 = 0)
    (images : DecoderImages base s.mem text)
    (textSeparate : (localFrame root).Disjoint text)
    (inputFit : (inputArea s).Valid) (inputSeparate : (localFrame root).Disjoint (inputArea s))
    (inputRead : ∀ p, (inputArea s).Contains p → s.mem.canRead p 1 = true) :
    CallerGeometry base s := by
  let workspace := addressState s
  have full := stackRegion_valid root 1920 stack.space
  have storageEq : regionSlice (localFrame root) 512 704 = storageArea s :=
    childSlice depth (n := 704) (by decide)
  have frameEq : regionSlice (localFrame root) 768 448 = frameArea s :=
    childSlice depth (n := 448) (by decide)
  have localEq : regionSlice (localFrame root) 768 352 = localSlots workspace := by
    change _ = (⟨(addressState s).sp, 352⟩ : Region)
    rw [addressState_sp, ← frameEq]
    rfl
  have powerEq : regionSlice (localFrame root) 512 256 = stackArea workspace := by
    change _ = (⟨(addressState s).sp - 256#64, 256⟩ : Region)
    rw [addressState_sp, ← frameEq, regionSlice, regionSlice]
    congr 1
    bv_omega
  have mulEq : regionSlice (localFrame root) 704 64 = mulScratch workspace := by
    change _ = (⟨(addressState s).sp - 64#64, 64⟩ : Region)
    rw [addressState_sp, ← frameEq, regionSlice, regionSlice]
    congr 1
    bv_omega
  have outEq : regionSlice (localFrame root) 1216 128 = callerOutput s := by
    rw [callerOutput, out]
    have eq := rootSlice depth 0 128
    simpa [slot] using eq
  have resultEq : callerOutput s = resultArea workspace := by
    have address : workspace.readReg64 .x19 = s.readReg64 .x1 := addressState_output s
    simp only [callerOutput, resultArea, address]
  have resultSlice := outEq.trans resultEq
  obtain ⟨storageFit, storageInside, _, _⟩ := stack.slice 512 704 (by decide)
  obtain ⟨locFit, locInside, locRead, locWrite⟩ := stack.slice 768 352 (by decide)
  obtain ⟨mulFit, mulInside, mulRead, mulWrite⟩ := stack.slice 704 64 (by decide)
  obtain ⟨_, powInside, powRead, powWrite⟩ := stack.slice 512 256 (by decide)
  obtain ⟨outFit, outInside, _, outWrite⟩ := stack.slice 1216 128 (by decide)
  rw [storageEq] at storageFit storageInside
  rw [localEq] at locFit locInside locRead locWrite
  rw [mulEq] at mulFit mulInside mulRead mulWrite
  rw [powerEq] at powInside powRead powWrite
  rw [outEq, resultEq] at outFit outInside outWrite
  have range := decoder_range depth stack inputFit inputSeparate inputRead
  have below : 704 ≤ s.sp.toNat := by
    rw [depth, BitVec.toNat_sub_of_le (by change 704 ≤ root.toNat; have := stack.space; omega)]
    change 704 ≤ root.toNat - 704
    have := stack.space
    omega
  have wsNat : workspace.sp.toNat = s.sp.toNat - 448 := by
    rw [addressState_sp, frameArea, BitVec.toNat_sub_of_le (by change 448 ≤ s.sp.toNat; omega)]
    rfl
  have bounds : 256 ≤ workspace.sp.toNat := by rw [wsNat]; omega
  have spBits : s.sp &&& 15#64 = 0#64 := beq_iff_eq.mp range.aligned
  rw [BitVec.toNat_eq, BitVec.toNat_and, show (15#64).toNat = 2^4-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod] at spBits
  change s.sp.toNat % 16 = 0 at spBits
  have localAligned : workspace.sp.toNat % 16 = 0 := by
    rw [wsNat]
    omega
  have outputAligned : (resultArea workspace).base.toNat % 8 = 0 := by
    rw [← resultEq, callerOutput, out]
    change s.sp.toNat % 8 = 0
    omega
  have keep {x y : Region} (a : ∀ p, x.Contains p → (localFrame root).Contains p)
      (b : ∀ p, y.Contains p → text.Contains p) : x.Disjoint y :=
    fun p h => textSeparate p ⟨a p h.1, b p h.2⟩
  have disjoint {a b c d : Nat} (order : a + b ≤ c) (fit : c + d ≤ 1920) :=
    regionSlices_disjoint (localFrame root) a b c d full order fit
  have regionChild {r : Routine} {area : Region}
      (size : area = ⟨(imageAt base r).base, (imageAt base r).code.length⟩)
      (incl : ∀ p, area.Contains p → text.Contains p) : ChildText (imageAt base r) area workspace := by
    refine ⟨images.loaded r, size.symm ▸ images.childFit r, ?_⟩
    exact keep locInside incl
  refine {
    range := range
    storage := storageFit
    outputSeparate := storageEq ▸ outEq ▸ disjoint (a := 512) (b := 704) (c := 1216) (d := 128) (by decide) (by decide)
    fields := {
      slots := ⟨locFit, localAligned, locRead, locWrite, aligned, images.literalFit,
        fun off yes p hit => images.literalRead p (images.literal off yes p hit),
        fun off yes => keep locInside (images.literal off yes)⟩
      wrapper := images.loaded .decoder
      mul := regionChild (r := .child .mul) rfl images.multiply
      add := regionChild (r := .child .add) rfl images.add
      sub := regionChild (r := .child .sub) rfl images.subtract
      freeze := regionChild (r := .child .freeze) rfl images.freeze
      pow := regionChild (r := .child .pow) rfl images.power
      mulScratch := ⟨mulFit, mulEq ▸ localEq ▸ disjoint (a := 704) (b := 64) (c := 768) (d := 352) (by decide) (by decide),
        fun off yes => keep mulInside (images.literal off yes), keep mulInside images.multiply,
        mulRead, mulWrite⟩
      powScratch := ⟨bounds, powerEq ▸ localEq ▸ disjoint (a := 512) (b := 256) (c := 768) (d := 352) (by decide) (by decide),
        keep powInside images.power, keep powInside images.product,
        keep powInside (images.literal exponentOffset (by decide)),
        keep powInside (images.literal coefficientOffset (by decide)),
        keep powInside (images.literal sqrtMinusOneOffset (by decide)), powRead, powWrite⟩ }
    result := ⟨outFit, outputAligned,
      (by
        rw [← resultSlice, ← localEq]
        exact fun p h => disjoint (a := 768) (b := 352) (c := 1216) (d := 128) (by decide) (by decide) p ⟨h.2, h.1⟩),
      keep outInside images.multiply,
      (by rw [← mulEq, ← resultSlice]; exact disjoint (a := 704) (b := 64) (c := 1216) (d := 128) (by decide) (by decide)), outWrite⟩
    literalSeparate := fun off yes => keep storageInside (images.literal off yes)
    literals := images.literalValue s rfl }

theorem DecoderImages.transfer {base : BitVec 64} {m n : Arm64.Memory} {text : Region}
    (images : DecoderImages base m text)
    (same : ∀ p, text.Contains p → n.cells p = m.cells p) :
    DecoderImages base n text := by
  refine { images with loaded := ?_, literalRead := ?_, literalValue := ?_ }
  · intro r
    exact codeLoaded_of_cells (images.loaded r) fun i fits => same _ (images.code r i fits)
  · intro p hp
    refine (canRead_cells_eq _ _ p 1 ?_).trans (images.literalRead p hp)
    intro i hi
    have : i = 0 := by omega
    subst i
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using same p hp
  · intro s hm off yes
    have r : Crypto.X25519.Add.ARM64.readWords s.mem (literalField base off).base =
        Crypto.X25519.Add.ARM64.readWords m (literalField base off).base := by
      rw [hm]
      apply Crypto.X25519.Invert.ARM64.readWords_of_cells
      intro i fits
      exact same _ (images.literal off yes _ (caller_region_contains_offset _
        (images.literalFit off yes) i fits))
    change (Crypto.X25519.Add.ARM64.readWords s.mem (literalField base off).base).bytes = _
    rw [r]
    exact images.literalValue (s.setMem m) rfl off yes

theorem decoder_ownership {base root : BitVec 64} {s : State} {text : Region} {scope : BorrowScope}
    (depth : s.sp = root - 704#64) (stack : Stack root s.mem) (out : s.readReg64 .x1 = s.sp)
    (images : DecoderImages base s.mem text) (textOwned : ∀ p, text.Contains p → scope.protected p)
    (stackOwned : ∀ p, (localFrame root).Contains p → scope.exclusive p)
    (inputOwned : ∀ p, (inputArea s).Contains p → scope.protected p) :
    Ownership base scope s := by
  have beneath : regionSlice (localFrame root) 512 704 = storageArea s :=
    childSlice depth (n := 704) (by decide)
  have dst : regionSlice (localFrame root) 1216 128 = callerOutput s := by
    rw [callerOutput, out]
    simpa [slot] using rootSlice depth 0 128
  refine ⟨?_, inputOwned, ?_, fun off yes p hit => textOwned p (images.literal off yes p hit),
    fun r i fit => textOwned _ (images.code r i fit)⟩
  · intro p hit
    exact stackOwned p ((stack.slice 512 704 (by decide)).2.1 p (beneath ▸ hit))
  · intro p hit
    exact stackOwned p ((stack.slice 1216 128 (by decide)).2.1 p (dst ▸ hit))

end Crypto.Ed25519.Verify.ARM64
