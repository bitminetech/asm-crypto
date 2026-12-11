import Proofs.Ed25519PointAdd.RISCV64Admission

namespace Crypto.Ed25519.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.PointEncode.RISCV64 (areaAccess)

set_option maxRecDepth 12000

def multiplyCall {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .multiply) :
    Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (childBase base .multiply) := by
  let u := called i s
  have regs := calledRegisters s i
  have v := stage_slots i
  have txt := h.childText .multiply
  change Crypto.Ed25519.FeMul.RISCV64.Standard.Invocation (childBase base .multiply)
  have left : Crypto.Ed25519.FeMul.RISCV64.leftAddr u = SlotAddress base s (stage i).left := h.arguments.1
  have right : Crypto.Ed25519.FeMul.RISCV64.rightAddr u = SlotAddress base s (stage i).right := h.arguments.2.1
  have dst : Crypto.Ed25519.FeMul.RISCV64.resultAddr u = SlotAddress base s (stage i).dst := h.arguments.2.2
  have sepL := h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
  have sepR := h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
  have sepC := h.resultCode .multiply

  have scratch := h.mulScratch
  have scratchAddr : Crypto.Ed25519.FeMul.RISCV64.scratchRegion u = ⟨s.reg 2#5 - 64#64, 64⟩ := by
    change (⟨u.reg 2#5 - 64#64, 64⟩ : Region) = _
    rw [show u.reg 2#5 = s.reg 2#5 from regs.stack]
  have scratchCode : (Crypto.Ed25519.FeMul.RISCV64.scratchRegion u).Disjoint
      (childRegion base .multiply) := by
    rw [scratchAddr]
    intro p both
    exact c.stackShared p (h.scratchInside both.1) (.inr (.inl ⟨.multiply, both.2⟩))
  have scratchAccess p (inside : (Crypto.Ed25519.FeMul.RISCV64.scratchRegion u).Contains p) :=
    areaAccess (region := Crypto.Ed25519.FeMul.RISCV64.scratchRegion u) scratch p inside

  refine {
    cpu := u
    pc := (h.enterPC.trans (congrArg (childBase base) op))
    code := txt.loaded
    baseAligned := h.childAlignment .multiply
    stackAligned := h.enterAligned
    resultAligned := dst.symm ▸ (h.slotExtent v.2.2.1).2
    leftAligned := left.symm ▸ (h.slotExtent v.1).2
    rightAligned := right.symm ▸ (h.slotExtent v.2.1).2
    returnAligned := h.linkEven
    codeExtent := txt.ram.noWrap
    resultExtent := dst.symm ▸ (h.slotExtent v.2.2.1).1.noWrap
    leftExtent := left.symm ▸ (h.slotExtent v.1).1.noWrap
    rightExtent := right.symm ▸ (h.slotExtent v.2.1).1.noWrap
    separateLeft := dst.symm ▸ left.symm ▸ sepL
    separateRight := dst.symm ▸ right.symm ▸ sepR
    separateCode := dst.symm ▸ sepC
    executable := txt.exec
    writable := fun p hp => regs.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (dst ▸ hp)
    leftReadable := fun p hp => regs.memory.symm ▸ h.leftRead p (left ▸ hp)
    rightReadable := fun p hp => regs.memory.symm ▸ h.rightRead p (right ▸ hp)
    scratchExtent := scratch.ram.noWrap
    scratchLeft := scratchAddr.symm ▸ left.symm ▸ h.scratchDisjoint v.1
    scratchRight := scratchAddr.symm ▸ right.symm ▸ h.scratchDisjoint v.2.1
    scratchOutput := scratchAddr.symm ▸ dst.symm ▸ h.scratchDisjoint v.2.2.1
    scratchCode := scratchCode
    scratchReadable := fun p hp => (scratchAccess p hp).1
    scratchWritable := fun p hp => (scratchAccess p hp).2 }

def addCall {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .add) :
    Crypto.Ed25519.Add.RISCV64.Standard.Invocation (childBase base .add) := by
  let u := called i s
  have regs := calledRegisters s i
  have v := stage_slots i
  have txt := h.childText .add
  change Crypto.Ed25519.Add.RISCV64.Standard.Invocation (childBase base .add)
  have left : Crypto.Ed25519.Add.RISCV64.Standard.leftAddr u = SlotAddress base s (stage i).left := h.arguments.1
  have right : Crypto.Ed25519.Add.RISCV64.Standard.rightAddr u = SlotAddress base s (stage i).right := h.arguments.2.1
  have dst : Crypto.Ed25519.Add.RISCV64.Standard.resultAddr u = SlotAddress base s (stage i).dst := h.arguments.2.2
  have sepL := h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
  have sepR := h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
  have sepC := h.resultCode .add

  refine {
    cpu := u
    pc := (h.enterPC.trans (congrArg (childBase base) op))
    code := txt.loaded
    baseAligned := h.childAlignment .add
    stackAligned := h.enterAligned
    resultAligned := dst.symm ▸ (h.slotExtent v.2.2.1).2
    leftAligned := left.symm ▸ (h.slotExtent v.1).2
    rightAligned := right.symm ▸ (h.slotExtent v.2.1).2
    returnAligned := h.linkEven
    codeExtent := txt.ram.noWrap
    resultExtent := dst.symm ▸ (h.slotExtent v.2.2.1).1.noWrap
    leftExtent := left.symm ▸ (h.slotExtent v.1).1.noWrap
    rightExtent := right.symm ▸ (h.slotExtent v.2.1).1.noWrap
    leftDisjoint := dst.symm ▸ left.symm ▸ sepL
    rightDisjoint := dst.symm ▸ right.symm ▸ sepR
    separateCode := dst.symm ▸ sepC
    executable := txt.exec
    writable := fun p hp => regs.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (dst ▸ hp)
    leftReadable := fun p hp => regs.memory.symm ▸ h.leftRead p (left ▸ hp)
    rightReadable := fun p hp => regs.memory.symm ▸ h.rightRead p (right ▸ hp) }

def subCall {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (h : StageBoundary c s i) (op : (stage i).operation = .sub) :
    Crypto.Ed25519.Sub.RISCV64.Standard.Invocation (childBase base .sub) := by
  let u := called i s
  have regs := calledRegisters s i
  have v := stage_slots i
  have txt := h.childText .sub
  change Crypto.Ed25519.Sub.RISCV64.Standard.Invocation (childBase base .sub)
  have left : Crypto.Ed25519.Sub.RISCV64.Standard.leftAddr u = SlotAddress base s (stage i).left := h.arguments.1
  have right : Crypto.Ed25519.Sub.RISCV64.Standard.rightAddr u = SlotAddress base s (stage i).right := h.arguments.2.1
  have dst : Crypto.Ed25519.Sub.RISCV64.Standard.resultAddr u = SlotAddress base s (stage i).dst := h.arguments.2.2
  have sepL := h.slotDisjoint v.2.2.1 v.1 v.2.2.2.1
  have sepR := h.slotDisjoint v.2.2.1 v.2.1 v.2.2.2.2
  have sepC := h.resultCode .sub

  refine {
    cpu := u
    pc := (h.enterPC.trans (congrArg (childBase base) op))
    code := txt.loaded
    baseAligned := h.childAlignment .sub
    stackAligned := h.enterAligned
    resultAligned := dst.symm ▸ (h.slotExtent v.2.2.1).2
    leftAligned := left.symm ▸ (h.slotExtent v.1).2
    rightAligned := right.symm ▸ (h.slotExtent v.2.1).2
    returnAligned := h.linkEven
    codeExtent := txt.ram.noWrap
    resultExtent := dst.symm ▸ (h.slotExtent v.2.2.1).1.noWrap
    leftExtent := left.symm ▸ (h.slotExtent v.1).1.noWrap
    rightExtent := right.symm ▸ (h.slotExtent v.2.1).1.noWrap
    leftDisjoint := dst.symm ▸ left.symm ▸ sepL
    rightDisjoint := dst.symm ▸ right.symm ▸ sepR
    separateCode := dst.symm ▸ sepC
    executable := txt.exec
    writable := fun p hp => regs.memory.symm ▸ h.slotWritable v.2.2.1 (destination_private i) p (dst ▸ hp)
    leftReadable := fun p hp => regs.memory.symm ▸ h.leftRead p (left ▸ hp)
    rightReadable := fun p hp => regs.memory.symm ▸ h.rightRead p (right ▸ hp) }

end Crypto.Ed25519.PointAdd.RISCV64
