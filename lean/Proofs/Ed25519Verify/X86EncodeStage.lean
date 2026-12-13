import Proofs.Ed25519Verify.X86MultiplyStage
import Proofs.Ed25519Sign.X86Encode

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice stackRegion_valid frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.Sign.X86_64.Encode (Text CodeResources imageRegion freezeImage mulImage powerImage)
open Crypto.Ed25519.FePow.X86_64 (wrapperArea)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointEncode.X86_64
  (Call EncoderResult SamePublic serialPairedBounded instructionBound encoderRegion exponentRegion powerBase
    multiplyBase freezeBase stackRegion returnRegion inputRegion outputRegion readFootprint borrow pointAt)

def encodeBase (base : Val) := Stage.encode.address base

def encodeSignBase (base : Val) := base - 0x170#64

theorem encode_rebase (base : Val) : Crypto.Ed25519.Sign.X86_64.Encode.address (encodeSignBase base) =
    encodeBase base := by
  change base - 0x170#64 + 0x11f0#64 = base + 0x1080#64
  bv_omega

theorem encodeRegions {base : Val} {root s t : Cpu} (call : EnteredStage .encode base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    stackRegion t = regionSlice (frame root) 776 392 ∧
    returnRegion t = regionSlice (frame root) 1168 8 ∧
    inputRegion t = regionSlice (frame root) 1560 128 ∧
    outputRegion t = regionSlice (frame root) 1176 32 := by
  let sp := root.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨sp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  have inp : t.regs.get .rdi = s.regs.get .rsp + 384#64 := congrArg Prod.fst call.args
  have out : t.regs.get .rsi = s.regs.get .rsp := congrArg (fun p => p.2.1) call.args
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stackRegion, call.sp, outerSP, slice 776 392 (by decide), BitVec.sub_sub, BitVec.sub_sub]; rfl
  · rw [returnRegion, call.sp, outerSP, slice 1168 8 (by decide), BitVec.sub_sub]; rfl
  · rw [inputRegion, inp, outerSP, slice 1560 128 (by decide)]
    congr 1
    change sp - 664#64 + 384#64 = sp - 280#64
    bv_omega
  · rw [outputRegion, out, outerSP, slice 1176 32 (by decide)]

def EncodeText (base : Val) (scope : BorrowScope) (physical : Authority) (t : Cpu) :=
  Text (encodeSignBase base) scope physical t

set_option maxRecDepth 1100 in
set_option maxHeartbeats 4000000 in
def encodeCall {base scope root s t physical} (c : FrameInput scope root physical)
    (call : EnteredStage .encode base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64)
    (returnCanon : canonical (Stage.encode.continuation base) = true)
    (code : EncodeText base scope physical t)
    (formed : WellFormed (pointAt t)) : Call (encodeBase base) := by
  have reb := encode_rebase base
  have layout : Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase (encodeBase base)) =
      imageRegion (Crypto.Ed25519.PointEncode.X86_64.multiplyBase (encodeBase base)) mulImage := by
    rw [← reb]
    exact Crypto.Ed25519.Sign.X86_64.Encode.multiplier_layout (encodeSignBase base)
  have text : CodeResources scope physical t (encodeBase base) Crypto.Ed25519.PointEncode.X86_64.encodeImage ∧
      (CodeResources scope physical t (powerBase (encodeBase base)) powerImage ∧
      (CodeResources scope physical t (Crypto.Ed25519.PointEncode.X86_64.multiplyBase (encodeBase base)) mulImage ∧
      CodeResources scope physical t (freezeBase (encodeBase base)) freezeImage)) := by
    rw [← reb]
    exact ⟨code.encoder, code.power, code.multiply, code.freeze⟩
  have expValid : (exponentRegion (encodeBase base)).Valid := by rw [← reb]; exact code.expValid
  have expOwned : ∀ p, (exponentRegion (encodeBase base)).Contains p → scope.shared p := by
    rw [← reb]; exact code.expOwned
  have expRead : ∀ p, (exponentRegion (encodeBase base)).Contains p → physical.readable p := by
    rw [← reb]; exact code.expRead
  have frameValid := stackRegion_valid _ _ c.space
  have inside (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : (frame root).Contains p :=
    regionSlice_inside _ _ _ frameValid fit p h
  have owned (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    c.own p (inside off n fit p h)
  have geom := encodeRegions call outerSP
  have stack := geom.1
  have ret := geom.2.1
  have input := geom.2.2.1
  have output := geom.2.2.2
  have outputFits : 1176 + 32 ≤ 1840 := by decide
  have spEq : t.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [call.sp, outerSP, BitVec.sub_sub]; rfl
  have stackNat : (t.regs.get .rsp).toNat + 672 = (root.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := c.space; omega)
  have fixed {p} (h : (encoderRegion (encodeBase base)).Contains p ∨
      (wrapperArea (powerBase (encodeBase base))).Contains p ∨
      (Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase (encodeBase base))).Contains p ∨
      (imageRegion (freezeBase (encodeBase base)) freezeImage).Contains p ∨
      (exponentRegion (encodeBase base)).Contains p) : scope.shared p := by
    rcases h with h | h | h | h | h
    · exact text.1.owned p h
    · exact text.2.1.owned p h
    · exact text.2.2.1.owned p (by rw [← layout]; exact h)
    · exact text.2.2.2.owned p h
    · exact expOwned p h
  have protect (p) (held : (borrow (encodeBase base) t).protected p) : scope.protected p := by
    rcases held with (h | h | h | h | h | h | h) | (h | h)
    · exact .inl (fixed (.inl h))
    · exact .inl (fixed (.inr (.inl h)))
    · exact .inl (fixed (.inr (.inr (.inl h))))
    · exact .inl (fixed (.inr (.inr (.inr (.inl h)))))
    · exact .inl (fixed (.inr (.inr (.inr (.inr h)))))
    · exact .inr (owned 1168 8 (by decide) p (ret ▸ h))
    · exact .inr (owned 1560 128 (by decide) p (input ▸ h))
    · exact .inr (owned 776 392 (by decide) p (stack ▸ h))
    · exact .inr (owned _ 32 outputFits p (output ▸ h))
  have apart (off len : Nat) (fit : off + len ≤ 1840)
      (retOrder : off + len ≤ 1168 ∨ 1176 ≤ off) (inpOrder : off + len ≤ 1560)
      (p : Val) (here : (regionSlice (frame root) off len).Contains p) :
      ¬readFootprint (encodeBase base) t p := by
    have domain (h : scope.shared p) := c.separate p h (owned off len fit p here)
    rintro (h | h | h | h | h | retByte | inByte)
    · exact domain (fixed (.inl h))
    · exact domain (fixed (.inr (.inl h)))
    · exact domain (fixed (.inr (.inr (.inl h))))
    · exact domain (fixed (.inr (.inr (.inr (.inl h)))))
    · exact domain (fixed (.inr (.inr (.inr (.inr h)))))
    · rcases retOrder with h | h
      · exact regionSlices_disjoint _ off len 1168 8 frameValid h
          (by change 1176 ≤ 1840; decide) p ⟨here, ret ▸ retByte⟩
      · exact regionSlices_disjoint _ 1168 8 off len frameValid h fit p ⟨ret ▸ retByte, here⟩
    · exact regionSlices_disjoint _ off len 1560 128 frameValid inpOrder
        (by change 1688 ≤ 1840; decide) p ⟨here, input ▸ inByte⟩
  refine {
    cpu := t
    auth := physical
    entry := call.address
    live := call.live
    code := text.1.bytes
    encodingCode := text.1.executable c.canonical
    power := text.2.1.bytes
    powerCode := text.2.1.executable c.canonical
    multiplier := text.2.2.1.bytes
    multiplierCode := text.2.2.1.executable c.canonical
    freeze := text.2.2.2.bytes
    freezeCode := text.2.2.2.executable c.canonical
    encoderFits := text.1.valid
    powerFits := text.2.1.valid
    multiplierFits := by rw [layout]; exact text.2.2.1.valid
    freezeFits := text.2.2.2.valid
    exponentFits := expValid
    inputFits := input.symm ▸ regionSlice_valid _ 1560 128 frameValid (by change 1688 ≤ 1840; decide)
    outputFits := output.symm ▸ regionSlice_valid _ _ 32 frameValid outputFits
    returnFits := ret.symm ▸ regionSlice_valid _ 1168 8 frameValid (by change 1176 ≤ 1840; decide)
    stackFits := by have := c.space; omega
    returnPC := call.link ▸ returnCanon
    addresses := fun p h => c.canonical p (protect p h)
    stackShared := fun p h => apart 776 392 (by decide) (.inl (by decide)) (by decide) p (stack ▸ h)
    outputShared := fun p h => apart _ 32 outputFits (.inr (by omega))
      (by decide) p (output ▸ h)
    stackOutput := ?_
    stackRead := fun p h => c.read p (inside 776 392 (by decide) p (stack ▸ h))
    stackWrite := fun p h => c.write p (inside 776 392 (by decide) p (stack ▸ h))
    returnRead := fun p h => c.read p (inside 1168 8 (by decide) p (ret ▸ h))
    inputRead := fun p h => c.read p (inside 1560 128 (by decide) p (input ▸ h))
    exponentRead := expRead
    outputWrite := fun p h => c.write p (inside _ 32 outputFits p (output ▸ h))
    inputValid := formed
    literal := by rw [← reb]; exact code.exponent
    inputAligned := ?_
    exponentAligned := by rw [← reb]; exact code.expAligned
    stackAligned := ?_ }
  · rw [stack, output]
    exact regionSlices_disjoint _ _ _ _ _ frameValid (by omega) outputFits
  · rw [input, show regionSlice (frame root) 1560 128 = _ from
      stackRegion_slice (root.regs.get .rsp) 1840 1560 128 (by decide)]
    change (root.regs.get .rsp - 280#64).toNat % 8 = 0
    have n := frame_base_end (root.regs.get .rsp) 280 (by have := c.space; omega)
    have := c.aligned
    change (root.regs.get .rsp - 280#64).toNat + 280 = _ at n
    omega
  · have := c.aligned
    omega

structure EncodeStage (base : Val) (scope : BorrowScope) (root before child : Cpu)
    (physical : Authority) : Prop where
  frameInput : FrameInput scope root physical
  call : EnteredStage .encode base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (Stage.encode.continuation base) = true
  text : EncodeText base scope physical child
  formed : WellFormed (pointAt child)

abbrev EncodeStage.native {base scope root before child physical}
    (r : EncodeStage base scope root before child physical) :=
  encodeCall r.frameInput r.call r.outerSP r.returnCanon r.text r.formed

set_option maxRecDepth 1100 in
theorem EncodeStage.scoped {base scope root before child physical}
    (r : EncodeStage base scope root before child physical) :
    ScopedAuthority scope r.native.borrowed := by
  have reb := encode_rebase base
  have layout : Crypto.Ed25519.FePow.X86_64.multiplierArea (powerBase (encodeBase base)) =
      imageRegion (Crypto.Ed25519.PointEncode.X86_64.multiplyBase (encodeBase base)) mulImage :=
    reb ▸ Crypto.Ed25519.Sign.X86_64.Encode.multiplier_layout (encodeSignBase base)
  have g := encodeRegions r.call r.outerSP
  have owned (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (regionSlice_inside _ _ _ (stackRegion_valid _ _ r.frameInput.space) fit p h)
  have write (p : Val) (w : (borrow (encodeBase base) child).exclusive p) : scope.exclusive p := by
    rcases w with h | h
    · exact owned 776 392 (by decide) p (g.1 ▸ h)
    · exact owned 1176 32 (by decide) p (g.2.2.2 ▸ h)
  have inside (p : Val) (h : (borrow (encodeBase base) child).protected p) : scope.protected p := by
    rcases h with (h | h | h | h | h | h | h) | h
    · exact .inl (r.text.encoder.owned p (reb ▸ h))
    · exact .inl (r.text.power.owned p (reb ▸ h))
    · exact .inl (r.text.multiply.owned p (by rw [reb, ← layout]; exact h))
    · exact .inl (r.text.freeze.owned p (reb ▸ h))
    · exact .inl (r.text.expOwned p (reb ▸ h))
    · exact .inr (owned 1168 8 (by decide) p (g.2.1 ▸ h))
    · exact .inr (owned 1560 128 (by decide) p (g.2.2.1 ▸ h))
    · exact .inr (write p h)
  have rights := r.native.toInvocation.permissions
  exact ⟨fun p h => inside p (rights.read p h), fun p h => write p (rights.write p h),
    fun p h => inside p (rights.exec p h)⟩

structure EncodeCompleted {base scope root before child physical}
    (r : EncodeStage base scope root before child physical) (out : Cpu) : Prop where
  result : EncoderResult r.native.toInvocation out
  pc : out.rip = Stage.encode.continuation base
  stack : out.regs.get .rsp = before.regs.get .rsp
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  frame : ∀ p, ¬(regionSlice (frame root) 776 392).Contains p →
    ¬(regionSlice (frame root) 1176 32).Contains p → out.mem.read p = child.mem.read p

set_option maxRecDepth 1100 in
set_option maxHeartbeats 4500000 in
theorem encode_pair {base scope root other s t u v left right}
    (a : EncodeStage base scope root s u left)
    (b : EncodeStage base scope other t v right)
    (sp : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ l r events, Replay scope u events l ∧ Replay scope v events r ∧
      events.length ≤ instructionBound ∧ EncodeCompleted a l ∧ EncodeCompleted b r := by
  have arg1 : u.regs.get .rdi = v.regs.get .rdi := by
    change (args u).1 = (args v).1
    rw [congrArg Prod.fst a.call.args, congrArg Prod.fst b.call.args]
    simp only [Stage.args, sp]
  have arg2 : u.regs.get .rsi = v.regs.get .rsi := by
    change (args u).2.1 = (args v).2.1
    rw [congrArg (fun x => x.2.1) a.call.args, congrArg (fun x => x.2.1) b.call.args]
    simp only [Stage.args, sp]
  have common : SamePublic a.native.toInvocation b.native.toInvocation :=
    ⟨by change u.regs.get .rsp = v.regs.get .rsp; rw [a.call.sp, b.call.sp, sp],
      arg1, arg2, a.call.link.trans b.call.link.symm⟩
  obtain ⟨l, r, events, ls, rs, cost, lr, rr⟩ := serialPairedBounded common
  have fileA := (encode_rebase base) ▸ a.text.fetch
  have fileB := (encode_rebase base) ▸ b.text.fetch
  have ga := encodeRegions a.call a.outerSP
  have gb := encodeRegions b.call b.outerSP
  refine ⟨l, r, events, Replay.ofEncode ls a.scoped fileA, Replay.ofEncode rs b.scoped fileB, cost,
    ⟨lr, lr.pc.trans a.call.link, ?_, fun i => (lr.saved i).trans (a.call.saved i), ?_⟩,
    ⟨rr, rr.pc.trans b.call.link, ?_, fun i => (rr.saved i).trans (b.call.saved i), ?_⟩⟩
  · rw [lr.stack, show a.native.toInvocation.cpu.regs.get .rsp = _ from a.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact ls.keeps p (fun e present h =>
      ((ls.accesses a.native.toInvocation.permissions e present).2.1 p h).elim
        (fun h => work (ga.1 ▸ h)) (fun h => dest (ga.2.2.2 ▸ h)))
  · rw [rr.stack, show b.native.toInvocation.cpu.regs.get .rsp = _ from b.call.sp, BitVec.sub_add_cancel]
  · intro p work dest
    exact rs.keeps p (fun e present h =>
      ((rs.accesses b.native.toInvocation.permissions e present).2.1 p h).elim
        (fun h => work (gb.1 ▸ h)) (fun h => dest (gb.2.2.2 ▸ h)))

#print axioms encode_pair

end Crypto.Ed25519.Verify.X86_64
