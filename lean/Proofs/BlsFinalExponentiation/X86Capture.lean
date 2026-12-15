import Proofs.BlsFinalExponentiation.X86Setup

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.HMACSHA256.X86_64 (pushedMemory)
open Crypto.HMACSHA256 (regionSlice_valid regionSlices_disjoint)
open Crypto.BlsFp12Mul (whole isCanonical element coefficient_valid coefficient_inside coefficientAt fp6_bytes_agree)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12CyclotomicPow.X86_64 (byteView_cells read64_agree)
open Crypto.BlsFp12CyclotomicPow.ARM64 (element_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable [FeatureProfile] {base : Val} {c : Invocation base} {s t : Cpu}

theorem Invocation.inputKept (c : Invocation base) {s : Cpu} (mem : s.mem = pushedMemory c.cpu 6)
    (p : Val) (hit : (whole (c.cpu.regs.get .rdi)).Contains p) :
    (byteView s.mem).cells p = (byteView c.cpu.mem).cells p := by
  rw [mem]
  exact byteView_cells (c.pushed p (fun save => c.stackInput p ⟨c.save_inside p save,hit⟩))

theorem Captured.input (cap : Captured c s) :
    element (byteView s.mem) c.layout.input = element (byteView c.cpu.mem) (c.cpu.regs.get .rdi) :=
  element_agree c.valid.source (c.inputKept cap.mem)

theorem Captured.canonical (cap : Captured c s) : isCanonical (byteView s.mem) c.layout.input := by
  intro i
  have coeff := fp6_bytes_agree _ _ (coefficient_valid c.valid.source i)
    (fun p hit => c.inputKept cap.mem p (coefficient_inside c.valid.source i p hit))
  change readFp6 (byteView s.mem) (coefficientAt c.layout.input i) = _ at coeff
  rw [coeff]
  exact c.canonical i

theorem Invocation.childValid (c : Invocation base) : c.layout.child.Valid := by
  change (children c.cpu).Valid
  rw [children_eq]
  exact regionSlice_valid _ _ _ c.stackValid (by change 0 + 3568 ≤ 3624; decide)

theorem Invocation.saveKept (c : Invocation base) (fit : needed ≤ c.size) (p : Val)
    (hit : (saves c.cpu).Contains p) : ¬Changed c.layout p := by
  have stk := c.save_inside p hit
  rintro (child|⟨i,dst,w⟩)
  · change (children c.cpu).Contains p at child
    rw [children_eq] at child
    rw [saves_eq] at hit
    exact regionSlices_disjoint _ 0 3568 3576 48 c.stackValid (by decide)
      (by change 3576 + 48 ≤ 3624; decide) p ⟨child,hit⟩
  · rcases Slot.writable c.valid fit (c.layoutValid fit) dst p w with out | work
    · exact c.stackOutput p ⟨stk,out⟩
    · exact c.stackWork p ⟨stk,work⟩

theorem Captured.cursor (cap : Captured c s) (fit : needed ≤ c.size) :
    Cursor c.cpu c.authority (c.cpu.regs.get .rsp - 56#64) c.layout 52 s := by
  have initial := c.resources fit
  refine ⟨cap.pc,cap.live,cap.stack,?_,c.room,?_,c.childValid,cap.pointers,?_,by intro h; contradiction⟩
  · have available := c.available
    have aligned := c.stackAligned
    rw [BitVec.sub_sub,BitVec.toNat_sub_of_le (by change 64 ≤ (c.cpu.regs.get .rsp).toNat; omega)]
    change ((c.cpu.regs.get .rsp).toNat - 64) % 16 = 8
    omega
  · change children c.cpu = _
    unfold children
    rw [BitVec.sub_sub,BitVec.sub_sub]
    rfl
  · have stable (p : Val) (outside : ¬(X86_64.stack c.cpu).Contains p) : s.mem.read p = c.cpu.mem.read p := by
      rw [cap.mem]
      exact c.pushed _ (fun hit => outside (c.save_inside p hit))
    refine ⟨⟨?_,c.placed.execute⟩,initial.code,initial.valid,initial.table,initial.aligned,
      c.tables.keep (fun p hit => stable p (fun stk => c.separated p (.inl stk) (.inr (.inl hit)))),
      initial.tables,initial.inputs,initial.area,initial.write,initial.wx⟩
    intro i j inside
    have hit := caller_region_contains_offset _ (c.code i) j inside
    have same := stable _ (fun stk => c.separated _ (.inl stk) (.inl ⟨i,hit⟩))
    exact (congrArg UInt8.ofBitVec same).trans (c.placed.image i j inside)

def Outside (c : Invocation base) (s : Cpu) :=
  ∀ p, ¬(parameters c.cpu c.size).exclusive p → s.mem.read p = c.cpu.mem.read p

theorem Invocation.initialOutside (c : Invocation base) {s : Cpu} (mem : s.mem = pushedMemory c.cpu 6) :
    Outside c s := by
  intro p outside
  rw [mem]
  exact c.pushed _ (fun hit => outside (.inl (c.save_inside p hit)))

theorem Outside.link (h : Outside c s) :
    s.mem.readSize .q (returnSlot c.cpu).base = c.cpu.mem.readSize .q (returnSlot c.cpu).base := by
  apply read64_agree
  intro j
  have hit := caller_region_contains_offset _ c.linkValid j.val j.isLt
  exact h _ (fun w => c.separated _ w (.inr (.inr (.inl hit))))

theorem Frame.outside (frame : Frame c.layout s t) (fit : needed ≤ c.size) (h : Outside c s) : Outside c t :=
  fun p away => (frame.cells p (fun hit => away (c.owns fit p hit))).trans (h p away)

end Crypto.BlsFinalExponentiation.X86_64
