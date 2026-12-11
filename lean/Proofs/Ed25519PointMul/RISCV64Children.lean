import Proofs.Ed25519PointMul.RISCV64Dispatch

namespace Crypto.Ed25519.PointMul.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Ed25519.PointEncode (WellFormed fields)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode forwardEven)
open Crypto.Ed25519.FePow.RISCV64 (ByteArea)
open Crypto.ARM64.Imported (caller_outside_delta disclosure_region_offset)
open Crypto.Poly1305.RISCV64 (aligned_add)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsFpSqrt.ARM64.Restricted (view)
set_option maxRecDepth 12000
set_option maxHeartbeats 3500000

theorem frameAligned {base : Addr} (c : Call base) : (frameRegion c.cpu).base.toNat % 16 = 0 := by
  have addr : (frameRegion c.cpu).base = c.cpu.reg 2#5 - 496#64 := by
    unfold frameRegion slice stackRegion
    bv_omega
  have below : 496#64 ≤ c.cpu.reg 2#5 := by show 496 ≤ (c.cpu.reg 2#5).toNat; have := c.stackFits; omega
  rw [addr, BitVec.toNat_sub_of_le below]
  change ((c.cpu.reg 2#5).toNat - 496) % 16 = 0
  have := c.stackAligned
  omega

theorem frameFits {base : Addr} (c : Call base) : 752 ≤ (frameRegion c.cpu).base.toNat := by
  have addr : (frameRegion c.cpu).base = c.cpu.reg 2#5 - 496#64 := by
    unfold frameRegion slice stackRegion
    bv_omega
  have below : 496#64 ≤ c.cpu.reg 2#5 := by show 496 ≤ (c.cpu.reg 2#5).toNat; have := c.stackFits; omega
  rw [addr, BitVec.toNat_sub_of_le below]
  have := c.stackFits
  change 752 ≤ (c.cpu.reg 2#5).toNat - 496
  omega

theorem readSlot {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) (off : Nat)
    (fit : off + 128 ≤ 1248) (aligned : off % 8 = 0) :
    ∀ p, (slice (stackRegion c.cpu) off 128).Contains p → s.mem.canRead p 1 = true := by
  intro p hit
  obtain ⟨j, rfl⟩ := disclosure_region_offset _ _ hit
  exact ((c.currentStack path).slice off 128 fit aligned (by decide)).read j.val j.isLt

theorem writeSlot {base : Addr} (c : Call base) {s : CPU} {events : List (List Access)}
    (path : Trace base c.cpu c.start events s) (off : Nat)
    (fit : off + 128 ≤ 1248) (aligned : off % 8 = 0) :
    ∀ p, (slice (stackRegion c.cpu) off 128).Contains p → s.mem.canWrite p 1 = true := by
  intro p hit
  obtain ⟨j, rfl⟩ := disclosure_region_offset _ _ hit
  exact ((c.currentStack path).slice off 128 fit aligned (by decide)).write j.val j.isLt
theorem doubleInput {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .double s u) :
    PointDouble.RISCV64.inputRegion u = Child.input .double c.cpu := by
  unfold PointDouble.RISCV64.inputRegion
  rw [d.left]
  rfl

theorem doubleOutput {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .double s u) :
    PointDouble.RISCV64.outputRegion u = Child.output .double c.cpu := by
  unfold PointDouble.RISCV64.outputRegion
  rw [d.next]
  rfl

theorem doubleScratch {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .double s u) :
    PointDouble.RISCV64.stackRegion u = Child.scratch .double c.cpu := by
  unfold PointDouble.RISCV64.stackRegion
  rw [d.stack]
  unfold frameRegion Child.scratch doubleStack slice
  congr 1
  bv_omega


def doubleCall {base : Addr} (c : Call base) {s u : CPU} {events : List (List Access)}
    (d : Dispatch c .double s u) (path : Trace base c.cpu c.start events u)
    (point : WellFormed (pointAt u (Child.input .double c.cpu).base)) :
    PointDouble.RISCV64.Call (doubleBase base) := by
  have stack := c.currentStack path
  let source := stack.slice 752 128 (by decide) (by decide) (by decide)
  let dest := stack.slice 880 128 (by decide) (by decide) (by decide)
  have inputAt := doubleInput d
  have outputAt := doubleOutput d
  have scratch := doubleScratch d
  refine {
    cpu := u
    entry := d.pc
    aligned := aligned_add base (BitVec.ofNat 64 doubleOffset) c.aligned (by decide)
    text := c.doubleText.native path
    child := fun child => (c.doubleFieldText child).native path
    stack := ?_
    stackFits := ?_
    stackAligned := d.stack.symm ▸ frameAligned c
    inputRAM := ?_
    inputAligned := ?_
    inputRead := ?_
    outputRAM := ?_
    outputAligned := ?_
    outputWrite := ?_
    returnEven := d.link.symm ▸ forwardEven _ _ (by have := c.aligned; omega) (by decide)
    stackShared := ?_
    outputShared := ?_
    stackOutput := ?_
    inputValid := ?_
  }
  · rw [scratch]
    exact stack.slice 192 560 (by decide) (by decide) (by decide)
  · rw [d.stack]
    exact Nat.le_trans (by decide) (frameFits c)
  · rw [inputAt]; exact source.ram
  · rw [inputAt]; exact source.aligned
  · rw [inputAt]; exact readSlot c path 752 (by decide) (by decide)
  · rw [outputAt]; exact dest.ram
  · rw [outputAt]; exact dest.aligned
  · rw [outputAt]; exact writeSlot c path 880 (by decide) (by decide)
  · intro p ps held
    rw [scratch] at ps
    have top := c.sliceContained (off := 192) (len := 560) (by decide) (by decide) ps
    unfold PointDouble.RISCV64.shared at held
    rcases held with text | ⟨child, text⟩ | data
    · exact c.stackShared p top (.inl (.inr (.inr (.inl text))))
    · exact c.stackShared p top (.inl (.inr (.inr (.inr (.inr ⟨child, text⟩)))))
    · rw [inputAt] at data
      exact c.separated (a := 192) (m := 560) (b := 752) (n := 128)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, data⟩
  · intro p ps held
    rw [outputAt] at ps
    have top := c.sliceContained (off := 880) (len := 128) (by decide) (by decide) ps
    unfold PointDouble.RISCV64.shared at held
    rcases held with text | ⟨child, text⟩ | data
    · exact c.stackShared p top (.inl (.inr (.inr (.inl text))))
    · exact c.stackShared p top (.inl (.inr (.inr (.inr (.inr ⟨child, text⟩)))))
    · rw [inputAt] at data
      exact c.separated (a := 880) (m := 128) (b := 752) (n := 128)
        (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, data⟩
  · rw [scratch, outputAt]
    exact c.separated (a := 192) (m := 560) (b := 880) (n := 128)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold PointDouble.RISCV64.input
    rw [inputAt]
    exact point

theorem doubleContained {base : Addr} {c : Call base} {s u : CPU}
    (d : Dispatch c .double s u) (p : Addr)
    (held : (PointDouble.RISCV64.borrow (doubleBase base) u).protected p) :
    (borrow base c.cpu).protected p := by
  rcases held with read | write
  · rcases read with code | ⟨op, code⟩ | data
    · exact .inl (.inl (.inr (.inr (.inl code))))
    · exact .inl (.inl (.inr (.inr (.inr (.inr ⟨op, code⟩)))))
    · rw [doubleInput d] at data
      exact .inr (.inl (c.sliceContained (off := 752) (len := 128) (by decide) (by decide) data))
  · rcases write with scratch | out
    · rw [doubleScratch d] at scratch
      exact .inr (.inl (c.sliceContained (off := 192) (len := 560) (by decide) (by decide) scratch))
    · rw [doubleOutput d] at out
      exact .inr (.inl (c.sliceContained (off := 880) (len := 128) (by decide) (by decide) out))
theorem addInput {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .add s u) :
    PointAdd.RISCV64.inputRegion u = Child.input .add c.cpu := by
  unfold PointAdd.RISCV64.inputRegion
  rw [d.left]
  rfl

theorem addOutput {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .add s u) :
    PointAdd.RISCV64.outputRegion u = Child.output .add c.cpu := by
  unfold PointAdd.RISCV64.outputRegion
  rw [d.addOut rfl]
  rfl

theorem addScratch {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .add s u) :
    PointAdd.RISCV64.stackRegion u = Child.scratch .add c.cpu := by
  unfold PointAdd.RISCV64.stackRegion
  rw [d.stack]
  unfold frameRegion Child.scratch addStack slice
  congr 1
  bv_omega


theorem addRight {base : Addr} {c : Call base} {s u : CPU} (d : Dispatch c .add s u) :
    PointAdd.RISCV64.rightRegion u = snapshotRegion c.cpu := by
  unfold PointAdd.RISCV64.rightRegion
  rw [d.next]
  rfl

def addCall {base : Addr} (c : Call base) {s u : CPU} {events : List (List Access)}
    (d : Dispatch c .add s u) (path : Trace base c.cpu c.start events u)
    (point : WellFormed (pointAt u (Child.input .add c.cpu).base))
    (right : WellFormed (pointAt u (snapshotRegion c.cpu).base)) :
    PointAdd.RISCV64.Call (addBase base) := by
  have stack := c.currentStack path
  let source := stack.slice 880 128 (by decide) (by decide) (by decide)
  let dest := stack.slice 752 128 (by decide) (by decide) (by decide)
  have inputAt := addInput d
  have outputAt := addOutput d
  have scratch := addScratch d
  refine {
    cpu := u
    entry := d.pc
    aligned := aligned_add base (BitVec.ofNat 64 addOffset) c.aligned (by decide)
    text := c.addText.native path
    child := fun child => (c.addFieldText child).native path
    stack := ?_
    stackFits := ?_
    stackAligned := d.stack.symm ▸ frameAligned c
    inputRAM := ?_
    inputAligned := ?_
    inputRead := ?_
    outputRAM := ?_
    outputAligned := ?_
    outputWrite := ?_
    returnEven := d.link.symm ▸ forwardEven _ _ (by have := c.aligned; omega) (by decide)
    stackShared := ?_
    outputShared := ?_
    stackOutput := ?_
    inputValid := ?_
    rightRAM := ?_
    rightAligned := ?_
    rightRead := ?_
    coefficientRAM := c.coefficientRAM
    coefficientRead := c.coefficientReadable path
    coefficientLoaded := c.coefficientAt path
    rightValid := ?_
  }
  · rw [scratch]
    exact stack.slice 0 752 (by decide) (by decide) (by decide)
  · rw [d.stack]
    exact Nat.le_trans (by decide) (frameFits c)
  · rw [inputAt]; exact source.ram
  · rw [inputAt]; exact source.aligned
  · rw [inputAt]; exact readSlot c path 880 (by decide) (by decide)
  · rw [addRight d]; exact (stack.slice 1008 128 (by decide) (by decide) (by decide)).ram
  · rw [addRight d]; exact (stack.slice 1008 128 (by decide) (by decide) (by decide)).aligned
  · rw [addRight d]; exact readSlot c path 1008 (by decide) (by decide)
  · rw [outputAt]; exact dest.ram
  · rw [outputAt]; exact dest.aligned
  · rw [outputAt]; exact writeSlot c path 752 (by decide) (by decide)
  · intro p ps held
    rw [scratch] at ps
    have top := c.sliceContained (off := 0) (len := 752) (by decide) (by decide) ps
    unfold PointAdd.RISCV64.shared at held
    rcases held with text | ⟨child, text⟩ | data
    · exact c.stackShared p top (.inl (.inr (.inl text)))
    · exact c.stackShared p top (.inl (.inr (.inr (.inr (.inl ⟨child, text⟩)))))
    · rcases data with input | right | coef
      · rw [inputAt] at input
        exact c.separated (a := 0) (m := 752) (b := 880) (n := 128)
          (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, input⟩
      · rw [addRight d] at right
        exact c.separated (a := 0) (m := 752) (b := 1008) (n := 128)
          (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, right⟩
      · exact c.stackShared p top (.inr (.inl coef))
  · intro p ps held
    rw [outputAt] at ps
    have top := c.sliceContained (off := 752) (len := 128) (by decide) (by decide) ps
    unfold PointAdd.RISCV64.shared at held
    rcases held with text | ⟨child, text⟩ | data
    · exact c.stackShared p top (.inl (.inr (.inl text)))
    · exact c.stackShared p top (.inl (.inr (.inr (.inr (.inl ⟨child, text⟩)))))
    · rcases data with input | right | coef
      · rw [inputAt] at input
        exact c.separated (a := 752) (m := 128) (b := 880) (n := 128)
          (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, input⟩
      · rw [addRight d] at right
        exact c.separated (a := 752) (m := 128) (b := 1008) (n := 128)
          (by decide) (by decide) (by decide) (by decide) (by decide) _ ⟨ps, right⟩
      · exact c.stackShared p top (.inr (.inl coef))
  · rw [scratch, outputAt]
    exact c.separated (a := 0) (m := 752) (b := 752) (n := 128)
      (by decide) (by decide) (by decide) (by decide) (by decide)
  · unfold PointAdd.RISCV64.input
    rw [inputAt]
    exact point
  · unfold PointAdd.RISCV64.rightInput
    rw [addRight d]
    exact right

theorem addContained {base : Addr} {c : Call base} {s u : CPU}
    (d : Dispatch c .add s u) (p : Addr)
    (held : (PointAdd.RISCV64.borrow (addBase base) u).protected p) :
    (borrow base c.cpu).protected p := by
  rcases held with read | write
  · rcases read with code | ⟨op, code⟩ | data
    · exact .inl (.inl (.inr (.inl code)))
    · exact .inl (.inl (.inr (.inr (.inr (.inl ⟨op, code⟩)))))
    · rcases data with input | right | coef
      · rw [addInput d] at input
        exact .inr (.inl (c.sliceContained (off := 880) (len := 128) (by decide) (by decide) input))
      · rw [addRight d] at right
        exact .inr (.inl (c.sliceContained (off := 1008) (len := 128) (by decide) (by decide) right))
      · exact .inl (.inr (.inl coef))
  · rcases write with scratch | out
    · rw [addScratch d] at scratch
      exact .inr (.inl (c.sliceContained (off := 0) (len := 752) (by decide) (by decide) scratch))
    · rw [addOutput d] at out
      exact .inr (.inl (c.sliceContained (off := 752) (len := 128) (by decide) (by decide) out))

end Crypto.Ed25519.PointMul.RISCV64
