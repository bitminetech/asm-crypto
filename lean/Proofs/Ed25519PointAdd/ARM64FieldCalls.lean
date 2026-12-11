import Proofs.Ed25519PointAdd.ARM64SlotAreas

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside addAligned16)
open Crypto.X25519.Add (fieldRegion)

set_option maxRecDepth 12000

theorem StageBoundary.targetPC {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) : (childEntry i s).pc = childBase base (stage i).operation := by
  have within : callStart i ≤ fieldOffset (stage i).operation := by fin_cases i <;> decide +kernel
  rw [(arguments i s).pc, h.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le within]
  rfl

theorem StageBoundary.link {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) : (childEntry i s).readReg64 .lr = base + BitVec.ofNat 64 (callStart i + 16) := by
  rw [(arguments i s).link, h.pc, BitVec.ofNat_add, BitVec.add_assoc]

theorem StageBoundary.linkAligned {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) : ((childEntry i s).readReg64 .lr).toNat % 4 = 0 := by
  rw [h.link, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
  have h₁ := c.codeAligned
  have h₂ : (BitVec.ofNat 64 (callStart i + 16)).toNat % 4 = 0 := by fin_cases i <;> decide +kernel
  omega

theorem StageBoundary.stackAligned {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) : (childEntry i s).spAligned = true := by
  unfold State.spAligned
  rw [(arguments i s).stack, h.stack, BitVec.sub_eq_add_neg]
  exact beq_iff_eq.mpr (addAligned16 _ _ (beq_iff_eq.mp c.stackAligned) (by decide))

theorem StageBoundary.scratchInside {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) {p : Word}
    (inside : (⟨s.sp - 64#64, 64⟩ : Region).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [h.scratchAddress] at inside
  have geom : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by simp [slice]
  exact slice_inside c.stackValid (by decide : 0 + 64 ≤ 736) (by decide) p (geom ▸ inside)

theorem StageBoundary.resultCode {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : Operation) :
    (fieldRegion (slotAddress base s (stage i).dst)).Disjoint (childRegion base op) := by
  intro p z
  have part : shared base c.cpu p := .inr (.inl ⟨op, z.2⟩)
  rcases h.slotInside (stage_slots i).2.2.1 (destination_private i) p z.1 with stk | out
  · exact c.stackShared p stk part
  · exact c.outputShared p out part

private theorem leftOnStack (i : Cursor) : ∃ x, (stage i).left = .local x := by
  fin_cases i <;> exact ⟨_, rfl⟩

private theorem rightOnStack (i : Cursor) : (stage i).right = .coefficient ∨ ∃ x, (stage i).right = .local x := by
  fin_cases i <;> first | exact .inl rfl | exact .inr ⟨_, rfl⟩

theorem StageBoundary.leftRead {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (p : Word) (inSlot : (fieldRegion (slotAddress base s (stage i).left)).Contains p) :
    s.mem.canRead p 1 = true := by
  obtain ⟨off, shape⟩ := leftOnStack i
  exact h.localReadable (shape ▸ (stage_slots i).1) p (shape ▸ inSlot)

theorem StageBoundary.rightRead {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (p : Word) (inSlot : (fieldRegion (slotAddress base s (stage i).right)).Contains p) :
    s.mem.canRead p 1 = true := by
  rcases rightOnStack i with literal | ⟨off, shape⟩
  · rw [literal, coefficientAddress] at inSlot
    exact h.coefficientRead p inSlot
  · exact h.localReadable (shape ▸ (stage_slots i).2.1) p (shape ▸ inSlot)

def multiplyCall {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    Crypto.Ed25519.FeMul.ARM64.Standard.Invocation (childBase base .multiply) := by
  let u := childEntry i s
  have r := arguments i s
  have v := stage_slots i
  have left : Crypto.Ed25519.FeMul.ARM64.leftAddr u = slotAddress base s (stage i).left := h.leftArgument
  have right : Crypto.Ed25519.FeMul.ARM64.rightAddr u = slotAddress base s (stage i).right := h.rightArgument
  have result : Crypto.Ed25519.FeMul.ARM64.resultAddr u = slotAddress base s (stage i).dst := h.dstArgument

  have scratch : Crypto.Ed25519.FeMul.ARM64.scratchRegion u = ⟨s.sp - 64#64, 64⟩ := by
    change (⟨u.sp - 64#64, 64⟩ : Region) = _
    rw [show u.sp = s.sp from r.stack]
  have geom : (⟨s.sp - 64#64, 64⟩ : Region).Valid := by
    rw [h.scratchAddress]
    have eq : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by simp [slice]
    rw [← eq]
    exact slice_valid c.stackValid (by decide : 0 + 64 ≤ 736) (by decide)
  have scratchCode : (Crypto.Ed25519.FeMul.ARM64.scratchRegion u).Disjoint (childRegion base .multiply) := by
    rw [scratch]
    intro p both
    exact c.stackShared p (h.scratchInside both.1) (.inr (.inl ⟨.multiply, both.2⟩))

  refine {
    cpu := u
    pc := h.targetPC.trans (congrArg (childBase base) op)
    live := r.status.trans h.live
    code := r.memory.symm ▸ h.child .multiply
    codeExtent := c.childFits .multiply
    resultExtent := result.symm ▸ h.slotExtent v.2.2.1
    leftExtent := left.symm ▸ h.slotExtent v.1
    rightExtent := right.symm ▸ h.slotExtent v.2.1
    separateLeft := result.symm ▸ left.symm ▸ h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
    separateRight := result.symm ▸ right.symm ▸ h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
    codeDisjoint := result.symm ▸ h.resultCode .multiply
    alignedResult := result.symm ▸ h.slotAligned v.2.2.1
    alignedLeft := left.symm ▸ h.slotAligned v.1
    alignedRight := right.symm ▸ h.slotAligned v.2.1
    alignedStack := h.stackAligned
    alignedReturn := h.linkAligned
    readLeft := fun p hp => r.memory.symm ▸ h.leftRead p (left ▸ hp)
    readRight := fun p hp => r.memory.symm ▸ h.rightRead p (right ▸ hp)
    writeResult := fun p hp => r.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (result ▸ hp)
    stackExtent := scratch.symm ▸ geom
    stackLeftDisjoint := scratch.symm ▸ left.symm ▸ h.scratchDisjoint v.1
    stackRightDisjoint := scratch.symm ▸ right.symm ▸ h.scratchDisjoint v.2.1
    stackResultDisjoint := scratch.symm ▸ result.symm ▸ h.scratchDisjoint v.2.2.1
    stackCodeDisjoint := scratchCode
    readStack := fun p hp => r.memory.symm ▸ h.stackRead p (h.scratchInside (scratch ▸ hp))
    writeStack := fun p hp => r.memory.symm ▸ h.stackWrite p (h.scratchInside (scratch ▸ hp)) }

def addCall {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    Crypto.Ed25519.Add.ARM64.Standard.Invocation (childBase base .add) := by
  let u := childEntry i s
  have r := arguments i s
  have v := stage_slots i
  have left : Crypto.Ed25519.Add.ARM64.Standard.leftAddr u = slotAddress base s (stage i).left := h.leftArgument
  have right : Crypto.Ed25519.Add.ARM64.Standard.rightAddr u = slotAddress base s (stage i).right := h.rightArgument
  have result : Crypto.Ed25519.Add.ARM64.Standard.resultAddr u = slotAddress base s (stage i).dst := h.dstArgument

  refine {
    cpu := u
    pc := h.targetPC.trans (congrArg (childBase base) op)
    live := r.status.trans h.live
    code := r.memory.symm ▸ h.child .add
    codeExtent := c.childFits .add
    resultExtent := result.symm ▸ h.slotExtent v.2.2.1
    leftExtent := left.symm ▸ h.slotExtent v.1
    rightExtent := right.symm ▸ h.slotExtent v.2.1
    leftDisjoint := result.symm ▸ left.symm ▸ h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
    rightDisjoint := result.symm ▸ right.symm ▸ h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
    codeDisjoint := result.symm ▸ h.resultCode .add
    alignedResult := result.symm ▸ h.slotAligned v.2.2.1
    alignedLeft := left.symm ▸ h.slotAligned v.1
    alignedRight := right.symm ▸ h.slotAligned v.2.1
    alignedStack := h.stackAligned
    alignedReturn := h.linkAligned
    readLeft := fun p hp => r.memory.symm ▸ h.leftRead p (left ▸ hp)
    readRight := fun p hp => r.memory.symm ▸ h.rightRead p (right ▸ hp)
    writeResult := fun p hp => r.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (result ▸ hp) }

def subCall {base : Word} {c : Invocation base} {s : State} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    Crypto.Ed25519.Sub.ARM64.Standard.Invocation (childBase base .sub) := by
  let u := childEntry i s
  have r := arguments i s
  have v := stage_slots i
  have left : Crypto.Ed25519.Sub.ARM64.Standard.leftAddr u = slotAddress base s (stage i).left := h.leftArgument
  have right : Crypto.Ed25519.Sub.ARM64.Standard.rightAddr u = slotAddress base s (stage i).right := h.rightArgument
  have result : Crypto.Ed25519.Sub.ARM64.Standard.resultAddr u = slotAddress base s (stage i).dst := h.dstArgument

  refine {
    cpu := u
    pc := h.targetPC.trans (congrArg (childBase base) op)
    live := r.status.trans h.live
    code := r.memory.symm ▸ h.child .sub
    codeExtent := c.childFits .sub
    resultExtent := result.symm ▸ h.slotExtent v.2.2.1
    leftExtent := left.symm ▸ h.slotExtent v.1
    rightExtent := right.symm ▸ h.slotExtent v.2.1
    leftDisjoint := result.symm ▸ left.symm ▸ h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
    rightDisjoint := result.symm ▸ right.symm ▸ h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
    codeDisjoint := result.symm ▸ h.resultCode .sub
    alignedResult := result.symm ▸ h.slotAligned v.2.2.1
    alignedLeft := left.symm ▸ h.slotAligned v.1
    alignedRight := right.symm ▸ h.slotAligned v.2.1
    alignedStack := h.stackAligned
    alignedReturn := h.linkAligned
    readLeft := fun p hp => r.memory.symm ▸ h.leftRead p (left ▸ hp)
    readRight := fun p hp => r.memory.symm ▸ h.rightRead p (right ▸ hp)
    writeResult := fun p hp => r.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (result ▸ hp) }

end Crypto.Ed25519.PointAdd.ARM64
