import Proofs.BlsFinalExponentiation.RISCVGrants

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp12Mul (whole)

variable {start : CPU} {a : BorrowScope} {l : Layout} {st : Stage} {s : CPU}

theorem Launch.inverse (h : Launch start a l st s) (op : st.site.op = .inverse) :
    CallReady s.pc s a (.inverse) := by
  have pc : s.pc = (inverseAnchor start).pc := by rw [h.pc,op]; rfl
  have t := h.storage.data.inv s pc
  have bound : 2528 ≤ 3728 := by decide
  have src := h.readable bound h.arg0
  have dst : s.reg 11#5 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  have linked := fun i => Linked.inverse pc i
  have placed := h.storage.placed
  refine ⟨{
    cpu := s, pc := rfl
    mapped := ⟨fun i => placed.loaded (linked i),fun i => (placed.place (linked i)).executable,
      fun i => placed.even (linked i),placed.inverseTail s pc⟩
    placement := fun i => placed.place (linked i)
    returnAligned := h.returnAligned, stackAligned := h.alignedSP
    stackAvailable := bound.trans h.available
    stackRAM := h.ram bound (by decide)
    input := src.window, output := out.window
    inputOutput := disjoint_rev (h.separate dst), inputStack := src.apart, outputStack := out.apart
    separated := ?_
    readInput := src.read, readStack := h.readFrame bound, writeStack := frame.write
    readOutput := out.read, writeOutput := write.write
    readConstants := fun p hit => (h.storage.tables p (.inverse pc hit)).1
    inputCanonical := h.canonical
    ambient := a
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p hit => (h.storage.tables p (.inverse pc hit)).2
    permissions := h.storage.permissions
    arithmetic := t.arithmetic
    arithmeticMatch := t.arithmeticMatch
    arithmeticInverse := t.arithmeticInverse
    localWindow := t.localWindow
    localMatch := t.localMatch
    exponent := t.exponent
    pool := t.pool
    addPool := t.addPool
    negPool := t.negPool
    one := t.one
    exponentMatch := t.exponentMatch
    oneMatch := t.oneMatch
    addMatch := t.addMatch
    negMatch := t.negMatch
    poolMatch := t.poolMatch
    inverseMatch := t.inverseMatch
  },rfl,rfl⟩
  · intro p ex shared
    rcases shared with ⟨i,hit⟩ | hit | hit
    · exact ex.elim (fun w => write.image (linked i) p ⟨w,hit⟩) (fun w => frame.image (linked i) p ⟨w,hit⟩)
    · exact ex.elim (fun w => write.constants p w (.inverse pc hit)) (fun w => frame.constants p w (.inverse pc hit))
    · exact ex.elim (fun w => h.separate dst p ⟨w,hit⟩) (fun w => src.apart p ⟨hit,w⟩)
  · intro p hit
    rcases hit with (⟨i,hit⟩ | hit | hit) | hit | hit
    · exact h.storage.cover p ⟨_,_,linked i,hit⟩
    · exact h.storage.protect p (h.storage.tables p (.inverse pc hit)).1
    · exact h.storage.protect p (src.read p hit)
    · exact h.storage.protect p (out.read p hit)
    · exact h.storage.protect p (h.readFrame bound p hit)

theorem Launch.multiply {r : Slot} (h : Launch start a l st s) (op : st.site.op = .multiply r) :
    CallReady s.pc s a (.multiply r) := by
  have pc : s.pc = (multiplyAnchor start).pc := by rw [h.pc,op]; rfl
  have t := h.storage.data.mul s pc
  have bound : 3104 ≤ 3728 := by decide
  have src := h.readable bound h.arg0
  have rhs : s.reg 11#5 = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have other := h.readable bound rhs
  have dst := h.arg2 (by simp [Site.arg2,op])
  have diff : (whole (s.reg 12#5)).Disjoint (whole (s.reg 11#5)) := by
    rw [dst,rhs]
    exact Slot.apart h.storage.valid (h.inputs.second r op).1
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  have linked := fun i => Linked.multiply pc i
  have placed := h.storage.placed
  refine ⟨{
    cpu := s, pc := rfl
    mapped := ⟨fun i => placed.loaded (linked i),fun i => (placed.place (linked i)).executable,
      fun i => placed.even (linked i),placed.multiplyTail s pc⟩
    placement := fun i => placed.place (linked i)
    returnAligned := h.returnAligned, stackAligned := h.alignedSP
    stackAvailable := bound.trans h.available
    stackRAM := h.ram bound (by decide)
    input := src.window, output := out.window
    inputOutput := disjoint_rev (h.separate dst), inputStack := src.apart, outputStack := out.apart
    separated := ?_
    readInput := src.read, readStack := h.readFrame bound, writeStack := frame.write
    readOutput := out.read, writeOutput := write.write
    readConstants := fun p hit => (h.storage.tables p (.multiply pc hit)).1
    inputCanonical := h.canonical
    ambient := a
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p hit => (h.storage.tables p (.multiply pc hit)).2
    permissions := h.storage.permissions
    other := other.window, otherOutput := disjoint_rev diff
    otherStack := other.apart, readOther := other.read
    otherCanonical := by
      change BlsFp12Mul.isCanonical s.mem (s.reg 11#5)
      rw [rhs]; exact (h.inputs.second r op).2
    arithmetic := t.arithmetic
    arithmeticMatch := t.arithmeticMatch
    arithmeticInverse := t.arithmeticInverse
    localWindow := t.localWindow
    localMatch := t.localMatch
  },rfl,rfl⟩
  · intro p ex shared
    rcases shared with ⟨i,hit⟩ | hit | hit | hit
    · exact ex.elim (fun w => write.image (linked i) p ⟨w,hit⟩) (fun w => frame.image (linked i) p ⟨w,hit⟩)
    · exact ex.elim (fun w => write.constants p w (.multiply pc hit)) (fun w => frame.constants p w (.multiply pc hit))
    · exact ex.elim (fun w => h.separate dst p ⟨w,hit⟩) (fun w => src.apart p ⟨hit,w⟩)
    · exact ex.elim (fun w => diff p ⟨w,hit⟩) (fun w => other.apart p ⟨hit,w⟩)
  · intro p hit
    rcases hit with (⟨i,hit⟩ | hit | hit | hit) | hit | hit
    · exact h.storage.cover p ⟨_,_,linked i,hit⟩
    · exact h.storage.protect p (h.storage.tables p (.multiply pc hit)).1
    · exact h.storage.protect p (src.read p hit)
    · exact h.storage.protect p (other.read p hit)
    · exact h.storage.protect p (out.read p hit)
    · exact h.storage.protect p (h.readFrame bound p hit)

end Crypto.BlsFinalExponentiation.RISCV64
