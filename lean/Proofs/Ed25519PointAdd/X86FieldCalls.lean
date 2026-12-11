import Proofs.Ed25519PointAdd.X86ChildAreas
import Proofs.Ed25519PointEncode.X86FieldAreas

namespace Crypto.Ed25519.PointAdd.X86_64
open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.ARM64 (disjointSlices)
open Crypto.Ed25519.PointEncode.X86_64 (codeRegionAccess)

set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def addCall {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    Crypto.Ed25519.Add.X86_64.Standard.Invocation (childBase base .add) := by
  let u := called i s
  have args := h.callEffect
  have slots := stage_slots i
  have left : Crypto.Ed25519.Add.X86_64.leftAddr u = slotAddress base s (stage i).left := args.left
  have right : Crypto.Ed25519.Add.X86_64.rightAddr u = slotAddress base s (stage i).right := args.right
  have out : Crypto.Ed25519.Add.X86_64.resultAddr u = slotAddress base s (stage i).dst := args.destination
  have link : Crypto.Ed25519.Add.X86_64.Standard.stackRegion u = nestedLink s := by
    unfold Crypto.Ed25519.Add.X86_64.Standard.stackRegion nestedLink Crypto.Ed25519.Add.X86_64.stackAddr
    rw [show u.regs.get .rsp = _ from args.stack]
  have code : Crypto.Ed25519.Add.X86_64.Standard.codeRegion (childBase base .add) = childRegion base .add := by
    have size : byteLength Crypto.Ed25519.Add.X86_64.instructions = 76 := by decide +kernel
    unfold childRegion Crypto.Ed25519.Add.X86_64.Standard.codeRegion
    change (⟨childBase base .add, 76⟩ : Region) = ⟨childBase base .add, byteLength Crypto.Ed25519.Add.X86_64.instructions⟩
    rw [size]
  have linkMember (p : Val) (inside : (Crypto.Ed25519.Add.X86_64.Standard.stackRegion u).Contains p) :
      (stackRegion c.cpu).Contains p := h.linkInside p (link ▸ inside)
  have wrote (p : Val) (inside : (fieldRegion (Crypto.Ed25519.Add.X86_64.resultAddr u)).Contains p) :
      (borrow base c.cpu).exclusive p := h.slotInside slots.2.2.1 (destination_private i) p (out ▸ inside)
  refine {
    cpu := u
    authority := c.auth
    pc := args.pc.trans (congrArg (childBase base) op)
    code := h.callCode .add
    live := args.live
    stackAligned := ?_
    resultAligned := out.symm ▸ h.slotAligned slots.2.2.1
    leftAligned := left.symm ▸ h.slotAligned slots.1
    rightAligned := right.symm ▸ h.slotAligned slots.2.1
    returnCanonical := h.returnCanonical
    codeExtent := code.symm ▸ c.childFits .add
    linkExtent := link.symm ▸ h.linkValid
    resultExtent := out.symm ▸ h.slotExtent slots.2.2.1
    leftExtent := left.symm ▸ h.slotExtent slots.1
    rightExtent := right.symm ▸ h.slotExtent slots.2.1
    separatesLeft := out.symm ▸ left.symm ▸ h.slotDisjoint slots.2.2.1 slots.1 slots.2.2.2.1
    separatesRight := out.symm ▸ right.symm ▸ h.slotDisjoint slots.2.2.1 slots.2.1 slots.2.2.2.2
    separatesCode := fun p both => disjointFromShared c p (wrote p both.1) (.inr (.inl ⟨.add, code ▸ both.2⟩))
    separatesLink := fun p both => h.linkSlot slots.2.2.1 p ⟨link ▸ both.2, out ▸ both.1⟩
    codeAccess := fun p inside => codeRegionAccess (c.childCode .add) (show (childRegion base .add).Contains p from code ▸ inside)
    linkAccess := fun p inside => ⟨c.addresses p (.inr (.inl (linkMember p inside))), c.stackRead p (linkMember p inside)⟩
    leftAccess := fun p inside => h.readSlot slots.1 (.inr (leftSlot i)) p (left ▸ inside)
    rightAccess := fun p inside => h.readSlot slots.2.1 (rightSlot i) p (right ▸ inside)
    writable := fun p inside => ⟨c.addresses p (.inr (wrote p inside)), h.slotWritable slots.2.2.1 (destination_private i) p (out ▸ inside)⟩
    }
  · have hAlign := h.linkAlign
    rw [← link] at hAlign
    exact hAlign

def subCall {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    Crypto.Ed25519.Sub.X86_64.Standard.Invocation (childBase base .sub) := by
  let u := called i s
  have args := h.callEffect
  have slots := stage_slots i
  have left : Crypto.Ed25519.Sub.X86_64.leftAddr u = slotAddress base s (stage i).left := args.left
  have right : Crypto.Ed25519.Sub.X86_64.rightAddr u = slotAddress base s (stage i).right := args.right
  have out : Crypto.Ed25519.Sub.X86_64.resultAddr u = slotAddress base s (stage i).dst := args.destination
  have link : Crypto.Ed25519.Sub.X86_64.Standard.stackRegion u = nestedLink s := by
    unfold Crypto.Ed25519.Sub.X86_64.Standard.stackRegion nestedLink Crypto.Ed25519.Sub.X86_64.stackAddr
    rw [show u.regs.get .rsp = _ from args.stack]
  have code : Crypto.Ed25519.Sub.X86_64.Standard.codeRegion (childBase base .sub) = childRegion base .sub := by
    have size : byteLength Crypto.Ed25519.Sub.X86_64.instructions = 78 := by decide +kernel
    unfold childRegion Crypto.Ed25519.Sub.X86_64.Standard.codeRegion
    change (⟨childBase base .sub, 78⟩ : Region) = ⟨childBase base .sub, byteLength Crypto.Ed25519.Sub.X86_64.instructions⟩
    rw [size]
  have linkMember (p : Val) (inside : (Crypto.Ed25519.Sub.X86_64.Standard.stackRegion u).Contains p) :
      (stackRegion c.cpu).Contains p := h.linkInside p (link ▸ inside)
  have wrote (p : Val) (inside : (fieldRegion (Crypto.Ed25519.Sub.X86_64.resultAddr u)).Contains p) :
      (borrow base c.cpu).exclusive p := h.slotInside slots.2.2.1 (destination_private i) p (out ▸ inside)
  refine {
    cpu := u
    authority := c.auth
    pc := args.pc.trans (congrArg (childBase base) op)
    code := h.callCode .sub
    live := args.live
    stackAligned := ?_
    resultAligned := out.symm ▸ h.slotAligned slots.2.2.1
    leftAligned := left.symm ▸ h.slotAligned slots.1
    rightAligned := right.symm ▸ h.slotAligned slots.2.1
    returnCanonical := h.returnCanonical
    codeExtent := code.symm ▸ c.childFits .sub
    linkExtent := link.symm ▸ h.linkValid
    resultExtent := out.symm ▸ h.slotExtent slots.2.2.1
    leftExtent := left.symm ▸ h.slotExtent slots.1
    rightExtent := right.symm ▸ h.slotExtent slots.2.1
    separatesLeft := out.symm ▸ left.symm ▸ h.slotDisjoint slots.2.2.1 slots.1 slots.2.2.2.1
    separatesRight := out.symm ▸ right.symm ▸ h.slotDisjoint slots.2.2.1 slots.2.1 slots.2.2.2.2
    separatesCode := fun p both => disjointFromShared c p (wrote p both.1) (.inr (.inl ⟨.sub, code ▸ both.2⟩))
    separatesLink := fun p both => h.linkSlot slots.2.2.1 p ⟨link ▸ both.2, out ▸ both.1⟩
    codeAccess := fun p inside => codeRegionAccess (c.childCode .sub) (show (childRegion base .sub).Contains p from code ▸ inside)
    linkAccess := fun p inside => ⟨c.addresses p (.inr (.inl (linkMember p inside))), c.stackRead p (linkMember p inside)⟩
    leftAccess := fun p inside => h.readSlot slots.1 (.inr (leftSlot i)) p (left ▸ inside)
    rightAccess := fun p inside => h.readSlot slots.2.1 (rightSlot i) p (right ▸ inside)
    writable := fun p inside => ⟨c.addresses p (.inr (wrote p inside)), h.slotWritable slots.2.2.1 (destination_private i) p (out ▸ inside)⟩
    }
  · have hAlign := h.linkAlign
    rw [← link] at hAlign
    exact hAlign

def mulCall {base : Val} {c : Invocation base} {s : Cpu} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    Crypto.Ed25519.FeMul.X86_64.Standard.Invocation (childBase base .multiply) := by
  let u := called i s
  have args := h.callEffect
  have slots := stage_slots i
  have left : Crypto.Ed25519.FeMul.X86_64.leftAddr u = slotAddress base s (stage i).left := args.left
  have right : Crypto.Ed25519.FeMul.X86_64.rightAddr u = slotAddress base s (stage i).right := args.right
  have out : Crypto.Ed25519.FeMul.X86_64.resultAddr u = slotAddress base s (stage i).dst := args.destination
  have link : Crypto.Ed25519.FeMul.X86_64.stackRegion u = nestedLink s := by
    unfold Crypto.Ed25519.FeMul.X86_64.stackRegion nestedLink Crypto.Ed25519.FeMul.X86_64.stackAddr
    rw [show u.regs.get .rsp = _ from args.stack]
  have code : Crypto.Ed25519.FeMul.X86_64.codeRegion (childBase base .multiply) = childRegion base .multiply := by
    have size : byteLength Crypto.Ed25519.FeMul.X86_64.instructions = 554 := by decide +kernel
    unfold childRegion Crypto.Ed25519.FeMul.X86_64.codeRegion
    change (⟨childBase base .multiply, 554⟩ : Region) = ⟨childBase base .multiply, byteLength Crypto.Ed25519.FeMul.X86_64.instructions⟩
    rw [size]
  have scratch : Crypto.Ed25519.FeMul.X86_64.scratchRegion u = nestedScratch s := by
    unfold Crypto.Ed25519.FeMul.X86_64.scratchRegion Crypto.X25519.Mul.X86_64.stackBase nestedScratch
    rw [show u.regs.get .rsp = _ from args.stack, BitVec.sub_sub]
    rfl
  have scratchMember (p : Val) (inside : (Crypto.Ed25519.FeMul.X86_64.scratchRegion u).Contains p) :
      (stackRegion c.cpu).Contains p := h.scratchInside p (scratch ▸ inside)
  have linkMember (p : Val) (inside : (Crypto.Ed25519.FeMul.X86_64.stackRegion u).Contains p) :
      (stackRegion c.cpu).Contains p := h.linkInside p (link ▸ inside)
  have wrote (p : Val) (inside : (fieldRegion (Crypto.Ed25519.FeMul.X86_64.resultAddr u)).Contains p) :
      (borrow base c.cpu).exclusive p := h.slotInside slots.2.2.1 (destination_private i) p (out ▸ inside)
  refine {
    cpu := u
    authority := c.auth
    pc := args.pc.trans (congrArg (childBase base) op)
    code := h.callCode .multiply
    live := args.live
    stackAligned := ?_
    resultAligned := out.symm ▸ h.slotAligned slots.2.2.1
    leftAligned := left.symm ▸ h.slotAligned slots.1
    rightAligned := right.symm ▸ h.slotAligned slots.2.1
    returnCanonical := h.returnCanonical
    codeExtent := code.symm ▸ c.childFits .multiply
    linkExtent := link.symm ▸ h.linkValid
    resultExtent := out.symm ▸ h.slotExtent slots.2.2.1
    leftExtent := left.symm ▸ h.slotExtent slots.1
    rightExtent := right.symm ▸ h.slotExtent slots.2.1
    separateLeft := out.symm ▸ left.symm ▸ h.slotDisjoint slots.2.2.1 slots.1 slots.2.2.2.1
    separateRight := out.symm ▸ right.symm ▸ h.slotDisjoint slots.2.2.1 slots.2.1 slots.2.2.2.2
    separatesCode := fun p both => disjointFromShared c p (wrote p both.1) (.inr (.inl ⟨.multiply, code ▸ both.2⟩))
    separatesLink := fun p both => h.linkSlot slots.2.2.1 p ⟨link ▸ both.2, out ▸ both.1⟩
    codeAccess := fun p inside => codeRegionAccess (c.childCode .multiply) (show (childRegion base .multiply).Contains p from code ▸ inside)
    linkAccess := fun p inside => ⟨c.addresses p (.inr (.inl (linkMember p inside))), c.stackRead p (linkMember p inside)⟩
    leftAccess := fun p inside => h.readSlot slots.1 (.inr (leftSlot i)) p (left ▸ inside)
    rightAccess := fun p inside => h.readSlot slots.2.1 (rightSlot i) p (right ▸ inside)
    writable := fun p inside => ⟨c.addresses p (.inr (wrote p inside)), h.slotWritable slots.2.2.1 (destination_private i) p (out ▸ inside)⟩
    scratchExtent := scratch.symm ▸ h.scratchValid
    scratchCode := fun p both => c.stackShared p (scratchMember p both.1) (.inr (.inl ⟨.multiply, code ▸ both.2⟩))
    scratchLink := ?_
    scratchLeft := scratch.symm ▸ left.symm ▸ h.scratchSlot slots.1
    scratchRight := scratch.symm ▸ right.symm ▸ h.scratchSlot slots.2.1
    scratchOutput := scratch.symm ▸ out.symm ▸ h.scratchSlot slots.2.2.1
    scratchRead := fun p inside => ⟨c.addresses p (.inr (.inl (scratchMember p inside))), c.stackRead p (scratchMember p inside)⟩
    scratchWrite := fun p inside => ⟨c.addresses p (.inr (.inl (scratchMember p inside))), c.stackWrite p (scratchMember p inside)⟩
    }
  · have hAlign := h.linkAlign
    rw [← link] at hAlign
    exact hAlign
  · rw [scratch, link, h.scratchGeometry, h.linkGeometry]
    exact disjointSlices c.stackValid (by decide : 0 + 72 ≤ 712) (by decide : 72 + 8 ≤ 712)
      (by decide) (by decide) (by decide)

end Crypto.Ed25519.PointAdd.X86_64
