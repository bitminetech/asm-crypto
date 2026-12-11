import Proofs.Ed25519PointMul.X86Dispatch

namespace Crypto.Ed25519.PointMul.X86_64
set_option maxRecDepth 8192

open X86 Crypto.Baseline
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)

def Child.scratchStart : Child → Nat
  | .double => 192
  | .add => 0

def Child.scratchLength : Child → Nat
  | .double => 520
  | .add => 712

def Child.inputStart : Child → Nat
  | .double => 720
  | .add => 848

def Child.outputStart : Child → Nat
  | .double => 848
  | .add => 720

def Child.scratch (ch : Child) (s : Cpu) := slice (stackRegion s) ch.scratchStart ch.scratchLength
def Child.input (ch : Child) (s : Cpu) := slice (stackRegion s) ch.inputStart 128
def Child.output (ch : Child) (s : Cpu) := slice (stackRegion s) ch.outputStart 128
def returnSlot (s : Cpu) := slice (stackRegion s) 712 8
def snapshot (s : Cpu) := slice (stackRegion s) 976 128

structure ChildLayout (s : Cpu) (ch : Child) (called : Cpu) : Prop where
  sp : called.regs.get .rsp = (returnSlot s).base
  input : called.regs.get .rdi = (ch.input s).base
  second : called.regs.get .rsi = (if match ch with | .double => true | .add => false
    then ch.output s else snapshot s).base
  addOutput : ch = .add → called.regs.get .rdx = (ch.output s).base

theorem Dispatch.layout {base : Val} {ch : Child} {s out : Cpu} {events} {c : Call base}
    (d : Dispatch base ch c.borrowed s out events) (stack : s.regs.get .rsp = c.cpu.regs.get .rsp - 440#64) :
    ChildLayout c.cpu ch out := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [d.regs, Regs.get_set_same, stack]
    unfold returnSlot slice stackRegion
    bv_omega
  · cases ch <;>
      rw [d.regs, Regs.get_set_ne _ _ _ _ (by decide)] <;>
      simp [argsRegisters, Child.input, Child.inputStart, slice, stackRegion, Regs.get_set_ne,
        Regs.get_set_same, stack] <;> bv_omega
  · cases ch <;>
      rw [d.regs, Regs.get_set_ne _ _ _ _ (by decide)] <;>
      simp [argsRegisters, Child.output, Child.outputStart, snapshot, slice, stackRegion, Regs.get_set_same,
        stack] <;> bv_omega
  · intro h
    subst ch
    rw [d.regs, Regs.get_set_ne _ _ _ _ (by decide)]
    simp [argsRegisters, Child.output, Child.outputStart, slice, stackRegion, Regs.get_set_same, stack]
    bv_omega

theorem ChildLayout.doubleScratch {s out : Cpu} (layout : ChildLayout s .double out) :
    PointDouble.X86_64.stackRegion out = Child.scratch .double s := by
  unfold PointDouble.X86_64.stackRegion Child.scratch Child.scratchLength
  rw [layout.sp]
  unfold returnSlot slice stackRegion Child.scratchStart
  congr 1
  bv_omega

theorem ChildLayout.addScratch {s out : Cpu} (layout : ChildLayout s .add out) :
    PointAdd.X86_64.stackRegion out = Child.scratch .add s := by
  unfold PointAdd.X86_64.stackRegion Child.scratch Child.scratchLength
  rw [layout.sp]
  unfold returnSlot slice stackRegion Child.scratchStart
  congr 1
  bv_omega

theorem ChildLayout.doubleIn {s out : Cpu} (layout : ChildLayout s .double out) :
    PointDouble.X86_64.inputRegion out = Child.input .double s := by
  unfold PointDouble.X86_64.inputRegion Child.input slice
  rw [layout.input]
  rfl

theorem ChildLayout.doubleOut {s out : Cpu} (layout : ChildLayout s .double out) :
    PointDouble.X86_64.outputRegion out = Child.output .double s := by
  unfold PointDouble.X86_64.outputRegion Child.output slice
  rw [layout.second]
  rfl

theorem ChildLayout.doubleReturn {s out : Cpu} (layout : ChildLayout s .double out) :
    PointDouble.X86_64.returnRegion out = returnSlot s := by
  unfold PointDouble.X86_64.returnRegion returnSlot slice
  rw [layout.sp]
  rfl

theorem ChildLayout.addIn {s out : Cpu} (layout : ChildLayout s .add out) :
    PointAdd.X86_64.inputRegion out = Child.input .add s := by
  unfold PointAdd.X86_64.inputRegion Child.input slice
  rw [layout.input]
  rfl

theorem ChildLayout.addRight {s out : Cpu} (layout : ChildLayout s .add out) :
    PointAdd.X86_64.rightRegion out = snapshot s := by
  unfold PointAdd.X86_64.rightRegion snapshot slice
  rw [layout.second]
  rfl

theorem ChildLayout.addOut {s out : Cpu} (layout : ChildLayout s .add out) :
    PointAdd.X86_64.outputRegion out = Child.output .add s := by
  unfold PointAdd.X86_64.outputRegion Child.output slice
  rw [layout.addOutput rfl]
  rfl

theorem ChildLayout.addReturn {s out : Cpu} (layout : ChildLayout s .add out) :
    PointAdd.X86_64.returnRegion out = returnSlot s := by
  unfold PointAdd.X86_64.returnRegion returnSlot slice
  rw [layout.sp]
  rfl

theorem Call.slotRead {base : Val} (c : Call base) {off bytes : Nat} (fit : off + bytes ≤ 1160)
    (positive : 0 < bytes) (p : Val) (inSlot : (slice (stackRegion c.cpu) off bytes).Contains p) :
    c.borrowed.readable p := by
  have held := slice_inside c.stackValid fit positive p inSlot
  exact ⟨c.stackRead p held, .inr (.inl held)⟩

theorem Call.slotWrite {base : Val} (c : Call base) {off bytes : Nat} (fit : off + bytes ≤ 1160)
    (positive : 0 < bytes) (p : Val) (inSlot : (slice (stackRegion c.cpu) off bytes).Contains p) :
    c.borrowed.writable p := by
  have held := slice_inside c.stackValid fit positive p inSlot
  exact ⟨c.stackWrite p held, .inl held⟩

theorem Call.slotCanonical {base : Val} (c : Call base) {off bytes : Nat} (fit : off + bytes ≤ 1160)
    (positive : 0 < bytes) (p : Val) (inSlot : (slice (stackRegion c.cpu) off bytes).Contains p) :
    canonical p = true :=
  c.addresses p (.inr (.inl (slice_inside c.stackValid fit positive p inSlot)))

theorem Call.childStack {base : Val} (c : Call base) (ch : Child) {t : Cpu}
    (layout : ChildLayout c.cpu ch t) :
    (t.regs.get .rsp).toNat % 16 = 8 ∧ ch.scratchLength ≤ (t.regs.get .rsp).toNat := by
  have shape : (returnSlot c.cpu).base = c.cpu.regs.get .rsp - 448#64 := by
    unfold returnSlot slice stackRegion
    bv_omega
  have floor := c.stackFits
  have fits : 448#64 ≤ c.cpu.regs.get .rsp := show 448 ≤ (c.cpu.regs.get .rsp).toNat by omega
  rw [layout.sp, shape, BitVec.toNat_sub_of_le fits]
  change ((c.cpu.regs.get .rsp).toNat - 448) % 16 = 8 ∧
    ch.scratchLength ≤ (c.cpu.regs.get .rsp).toNat - 448
  have aligned := c.stackAligned
  cases ch <;> simp only [Child.scratchLength] <;> omega

end Crypto.Ed25519.PointMul.X86_64
