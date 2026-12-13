import Proofs.Ed25519Verify.X86MultiplyStage
import Proofs.Ed25519PointAdd.X86Paired

namespace Crypto.Ed25519.Verify.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint
  stackRegion_slice stackRegion_valid frame_base_end)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Ed25519.Sign.X86_64 (Replay)
open Crypto.Ed25519.PointEncode (WellFormed)
open Crypto.Ed25519.PointAdd.X86_64
  (Invocation Call NativePath SamePublic SerialResult serial_addition pointAt childBytes childBase
   wrapperRegion childRegion stackRegion returnRegion inputRegion outputRegion rightRegion coefficientRegion borrow shared)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Keccak256 (byteLength)

def addBase (base : Val) := Stage.add.address base

theorem add_rebase (base : Val) : Crypto.Ed25519.PointMul.X86_64.addBase (multiplyBase base) = addBase base := by
  change (base + 0x880#64) + 0x280#64 = base + 0xb00#64
  bv_omega

theorem addRegions {base : Val} {root s t : Cpu} (call : EnteredStage .add base s t)
    (outerSP : s.regs.get .rsp = root.regs.get .rsp - 664#64) :
    stackRegion t = regionSlice (frame root) 456 712 ∧
    returnRegion t = regionSlice (frame root) 1168 8 ∧
    inputRegion t = regionSlice (frame root) 1304 128 ∧
    rightRegion t = regionSlice (frame root) 1432 128 ∧
    outputRegion t = regionSlice (frame root) 1560 128 := by
  let sp := root.regs.get .rsp
  have slice (off len : Nat) (within : off ≤ 1840) :
      regionSlice (frame root) off len = ⟨sp - BitVec.ofNat 64 (1840 - off), len⟩ :=
    stackRegion_slice _ _ _ _ within
  have inp : t.regs.get .rdi = s.regs.get .rsp + 128#64 := congrArg Prod.fst call.args
  have rhs : t.regs.get .rsi = s.regs.get .rsp + 256#64 := congrArg (fun p => p.2.1) call.args
  have out : t.regs.get .rdx = s.regs.get .rsp + 384#64 := congrArg (fun p => p.2.2.1) call.args
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [stackRegion, call.sp, outerSP, slice 456 712 (by decide), BitVec.sub_sub, BitVec.sub_sub]; rfl
  · rw [returnRegion, call.sp, outerSP, slice 1168 8 (by decide), BitVec.sub_sub]; rfl
  · rw [inputRegion, inp, outerSP, slice 1304 128 (by decide)]
    congr 1
    change sp - 664#64 + 128#64 = sp - 536#64
    bv_omega
  · rw [rightRegion, rhs, outerSP, slice 1432 128 (by decide)]
    congr 1
    change sp - 664#64 + 256#64 = sp - 408#64
    bv_omega
  · rw [outputRegion, out, outerSP, slice 1560 128 (by decide)]
    congr 1
    change sp - 664#64 + 384#64 = sp - 280#64
    bv_omega

structure AddStage (base : Val) (scope : BorrowScope) (root before child : Cpu)
    (physical : Authority) : Prop where
  frameInput : FrameInput scope root physical
  call : EnteredStage .add base before child
  outerSP : before.regs.get .rsp = root.regs.get .rsp - 664#64
  returnCanon : canonical (Stage.add.continuation base) = true
  text : Crypto.Ed25519.Sign.X86_64.Multiply.Text (multiplySignBase base) scope child physical
  formed : WellFormed (pointAt child (inputRegion child).base)
  rightFormed : WellFormed (pointAt child (rightRegion child).base)

private theorem add_text_base (base : Val) :
    Crypto.Ed25519.PointMul.X86_64.addBase (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)) =
      addBase base :=
  (congrArg Crypto.Ed25519.PointMul.X86_64.addBase (multiply_rebase base)).trans (add_rebase base)

private theorem add_text_footprint {base p : Val}
    (h : Crypto.Ed25519.PointAdd.X86_64.textFootprint (addBase base) p) :
    Crypto.Ed25519.PointMul.X86_64.textFootprint
      (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)) p := by
  have contain (area : Region) (hit : area.Contains p) :
      ∃ j < area.bytes, p = area.base + BitVec.ofNat 64 j := by
    have lo : area.base ≤ p := hit.1
    refine ⟨(p - area.base).toNat, ?_, (Crypto.ARM64.Imported.address_reconstruct area.base p).symm⟩
    rw [BitVec.toNat_sub_of_le lo]
    have h := hit.2
    change area.base.toNat ≤ p.toNat at lo
    omega
  rcases h with h | ⟨op, h⟩
  · obtain ⟨j, hj, addr⟩ := contain _ h
    exact .inr (.inl ⟨j, hj, by rw [add_text_base]; exact addr⟩)
  · obtain ⟨j, hj, addr⟩ := contain _ h
    exact .inr (.inr (.inr (.inl ⟨op, j, hj, by rw [add_text_base]; exact addr⟩)))

private theorem AddStage.codeOwned {base scope root before child physical}
    (r : AddStage base scope root before child physical) {p : Val}
    (h : Crypto.Ed25519.PointAdd.X86_64.textFootprint (addBase base) p) : scope.shared p :=
  r.text.owned p (add_text_footprint h)

private theorem AddStage.coefficientOwned {base scope root before child physical}
    (r : AddStage base scope root before child physical) {p : Val}
    (h : (coefficientRegion (addBase base)).Contains p) : scope.shared p :=
  r.text.coefficientOwned p (by
    change (coefficientRegion
      (Crypto.Ed25519.PointMul.X86_64.addBase
        (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)))).Contains p
    rw [add_text_base]; exact h)

theorem AddStage.scopeRefines {base scope root before child physical}
    (r : AddStage base scope root before child physical) :
    (∀ p, (borrow (addBase base) child).protected p → scope.protected p) ∧
    (∀ p, (borrow (addBase base) child).exclusive p → scope.exclusive p) := by
  have g := addRegions r.call r.outerSP
  have own (off n : Nat) (fit : off + n ≤ 1840) (p : Val)
      (hit : (regionSlice (frame root) off n).Contains p) : scope.exclusive p :=
    r.frameInput.own p (regionSlice_inside _ _ _ (stackRegion_valid _ _ r.frameInput.space) fit p hit)
  have wr (p : Val) (h : (borrow (addBase base) child).exclusive p) : scope.exclusive p :=
    h.elim (fun h => own 456 712 (by decide) p (g.1 ▸ h)) (fun h => own 1560 128 (by decide) p (g.2.2.2.2 ▸ h))
  refine ⟨?_, wr⟩
  intro p h
  rcases h with (code | ⟨op, code⟩ | ret | left | right | coeff) | write
  · exact .inl (r.codeOwned (.inl code))
  · exact .inl (r.codeOwned (.inr ⟨op, code⟩))
  · exact .inr (own 1168 8 (by decide) p (g.2.1 ▸ ret))
  · exact .inr (own 1304 128 (by decide) p (g.2.2.1 ▸ left))
  · exact .inr (own 1432 128 (by decide) p (g.2.2.2.1 ▸ right))
  · exact .inl (r.coefficientOwned coeff)
  · exact .inr (wr p write)

set_option maxRecDepth 4000 in
set_option maxHeartbeats 3000000 in
def AddStage.native {base scope root before child physical}
    (r : AddStage base scope root before child physical) : Call (addBase base) := by
  have g := addRegions r.call r.outerSP
  have frameValid := stackRegion_valid _ _ r.frameInput.space
  have inside (off n : Nat) (fit : off+n ≤ 1840) (p : Val)
      (h : (regionSlice (frame root) off n).Contains p) : (frame root).Contains p :=
    regionSlice_inside _ _ _ frameValid fit p h
  have apart (off len : Nat) (fit : off+len ≤ 1840)
      (retOrder : off+len ≤ 1168 ∨ 1176 ≤ off)
      (leftOrder : off+len ≤ 1304 ∨ 1432 ≤ off)
      (rightOrder : off+len ≤ 1432 ∨ 1560 ≤ off)
      (p : Val) (here : (regionSlice (frame root) off len).Contains p) :
      ¬shared (addBase base) child p := by
    have away (h : scope.shared p) := r.frameInput.separate p h (r.frameInput.own p (inside _ _ fit p here))
    have disj (n size : Nat) (fits : n+size ≤ 1840) (order : off+len ≤ n ∨ n+size ≤ off)
        (h : (regionSlice (frame root) n size).Contains p) : False := by
      rcases order with hleft | hright
      · exact regionSlices_disjoint _ off len n size frameValid hleft fits p ⟨here, h⟩
      · exact regionSlices_disjoint _ n size off len frameValid hright fit p ⟨h, here⟩
    rintro (code | ⟨op, code⟩ | ret | l | rhs | coeff)
    · exact away (r.codeOwned (.inl code))
    · exact away (r.codeOwned (.inr ⟨op, code⟩))
    · exact disj _ _ (by decide) retOrder (g.2.1 ▸ ret)
    · exact disj _ _ (by decide) leftOrder (g.2.2.1 ▸ l)
    · exact disj _ _ (by decide) rightOrder (g.2.2.2.1 ▸ rhs)
    · exact away (r.coefficientOwned coeff)
  have spEq : child.regs.get .rsp = root.regs.get .rsp - 672#64 := by
    rw [r.call.sp, r.outerSP, BitVec.sub_sub]; rfl
  have stackNat : (child.regs.get .rsp).toNat + 672 = (root.regs.get .rsp).toNat := by
    rw [spEq]
    exact frame_base_end _ _ (by have := r.frameInput.space; omega)
  have standardAlign (off n : Nat) (bound : off ≤ 1840) (multiple : off % 8 = 0) :
      (regionSlice (frame root) off n).base.toNat % 8 = 0 := by
    rw [show regionSlice (frame root) off n = _ from stackRegion_slice (root.regs.get .rsp) 1840 off n bound]
    have ar := frame_base_end (root.regs.get .rsp) (1840-off) (by have := r.frameInput.space; omega)
    have := r.frameInput.aligned
    change (root.regs.get .rsp - BitVec.ofNat 64 (1840-off)).toNat % 8 = 0
    omega
  have wrapperFits : (wrapperRegion (addBase base)).Valid := by
    rw [← add_text_base]; exact r.text.addValid
  have fieldFits (op) : (childRegion (addBase base) op).Valid := by
    rw [← add_text_base]; exact r.text.addFields op
  have permitted (p : Val) (h : Crypto.Ed25519.PointAdd.X86_64.textFootprint (addBase base) p) :
      canonical p = true ∧ physical.executable p :=
    ⟨r.frameInput.canonical p (.inl (r.codeOwned h)), r.text.executable p (add_text_footprint h)⟩
  refine ({
    cpu := child
    auth := physical
    entry := r.call.address
    live := r.call.live
    code := by rw [← add_text_base]; exact r.text.loaded.add
    wrapperCode := fun j fit => permitted _ (.inl (caller_region_contains_offset _ wrapperFits j fit))
    child := fun op => by rw [← add_text_base]; exact r.text.loaded.addField op
    childCode := fun op j fit => permitted _ (.inr ⟨op, caller_region_contains_offset _ (fieldFits op) j fit⟩)
    wrapperFits := wrapperFits
    codeAligned := by rw [← add_text_base]; exact r.text.align
    childFits := fieldFits
    inputFits := g.2.2.1.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    rightFits := g.2.2.2.1.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    coefficientFits := by rw [← add_text_base]; exact r.text.coefficientValid
    outputFits := g.2.2.2.2.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    returnFits := g.2.1.symm ▸ regionSlice_valid _ _ _ frameValid (by change _ ≤ 1840; decide)
    stackFits := by have := r.frameInput.space; omega
    stackAligned := by have := r.frameInput.aligned; omega
    inputAligned := g.2.2.1.symm ▸ standardAlign 1304 128 (by decide) (by decide)
    rightAligned := g.2.2.2.1.symm ▸ standardAlign 1432 128 (by decide) (by decide)
    outputAligned := g.2.2.2.2.symm ▸ standardAlign 1560 128 (by decide) (by decide)
    returnPC := r.call.link ▸ r.returnCanon
    addresses := fun p h => r.frameInput.canonical p (r.scopeRefines.1 p h)
    stackShared := fun p h => apart 456 712 (by decide) (.inl (by decide)) (.inl (by decide)) (.inl (by decide)) p (g.1 ▸ h)
    outputShared := fun p h => apart 1560 128 (by decide) (.inr (by decide)) (.inr (by decide)) (.inr (by decide)) p (g.2.2.2.2 ▸ h)
    stackOutput := by rw [g.1, g.2.2.2.2]; exact regionSlices_disjoint _ _ _ _ _ frameValid (by decide) (by change _ ≤ 1840; decide)
    stackRead := fun p h => r.frameInput.read p (inside _ _ (by decide) p (g.1 ▸ h))
    stackWrite := fun p h => r.frameInput.write p (inside _ _ (by decide) p (g.1 ▸ h))
    returnRead := fun p h => r.frameInput.read p (inside _ _ (by decide) p (g.2.1 ▸ h))
    inputRead := fun p h => r.frameInput.read p (inside _ _ (by decide) p (g.2.2.1 ▸ h))
    rightRead := fun p h => r.frameInput.read p (inside _ _ (by decide) p (g.2.2.2.1 ▸ h))
    coefficientRead := fun p h => r.text.coefficientRead p (by
      change (coefficientRegion (Crypto.Ed25519.PointMul.X86_64.addBase
        (Crypto.Ed25519.Sign.X86_64.Multiply.address (multiplySignBase base)))).Contains p
      rwa [add_text_base])
    outputWrite := fun p h => r.frameInput.write p (inside _ _ (by decide) p (g.2.2.2.2 ▸ h))
    inputValid := r.formed
    rightValid := r.rightFormed
    coefficientLoaded := by rw [← add_text_base]; exact r.text.coefficientBytes
    } : Call (addBase base))

end Crypto.Ed25519.Verify.X86_64
