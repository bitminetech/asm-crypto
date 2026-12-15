import Proofs.BlsFinalExponentiation.X86Grants

set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

namespace Crypto.BlsFinalExponentiation.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsFp12Mul (whole)

variable [FeatureProfile] {start : Cpu} {a : Authority} {l : Layout} {st : Stage} {s : Cpu}

theorem Launch.inverse (h : Launch start a l st s) (op : st.site.op = .inverse) :
    CallReady s.rip s a (.inverse) := by
  have pc : s.rip = (inverseAnchor start).rip := by
    rw [h.pc,callee,op,Op.x86Delta]
    cases hasADX <;> rfl
  have t := h.storage.data.inv s pc
  have images (i : BlsFp12Inverse.X86_64.Image) : i.region s = text start (.inverse i) := by
    unfold BlsFp12Inverse.X86_64.Image.region
    rw [inverse_image_address start s pc i]
    rfl
  have bound : 2344 ≤ 3560 := by decide
  have src := h.readable bound h.arg0
  have dst : s.regs.get .rsi = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  refine ⟨{
    cpu := s, authority := a, pc := rfl, live := h.live
    codeLoaded := fun i => by rw [inverse_image_address start s pc i]; exact h.storage.placed.image (.inverse i)
    executeCode := fun i => by rw [inverse_image_address start s pc i]; exact (h.storage.placed.execute (.inverse i)).code
    codeValid := fun i => by rw [images i]; exact h.storage.code _
    stackAvailable := Nat.le_trans bound h.available, stackAligned := h.alignedSP
    inputAligned := src.aligned, outputAligned := out.aligned
    inputValid := src.valid, outputValid := out.valid, incomingValid := h.validLink
    inputOutput := disjoint_rev (h.separate dst), inputStack := src.apart, outputStack := out.apart
    separated := ?_, returnCanonical := h.returnCanonical
    readInput := src.read, readStack := h.readFrame bound, writeStack := frame.write
    readOutput := out.read, writeOutput := write.write, readIncoming := h.readLink
    readConstants := fun p hit => h.storage.tables p (.inverse pc hit)
    canonicalInput := h.canonical
    addValid := t.addValid
    negValid := t.negValid
    poolValid := t.poolValid
    exponentValid := t.exponentValid
    oneValid := t.oneValid
    poolAligned := t.poolAligned
    exponentAligned := t.exponentAligned
    arithmeticValid := t.arithmeticValid
    arithmeticMatch := t.arithmeticMatch
    arithmeticInverse := t.arithmeticInverse
    localExtent := t.localExtent
    localAligned := t.localAligned
    localMatch := t.localMatch
    canonicalTarget := t.canonicalTarget
    canonicalLink := t.canonicalLink
    exponentMatch := t.exponentMatch
    oneMatch := t.oneMatch
    addMatch := t.addMatch
    negMatch := t.negMatch
    poolMatch := t.poolMatch
    inverseMatch := t.inverseMatch
  },rfl,rfl⟩
  intro p ex shared
  rcases shared with ⟨i,hit⟩ | hit | hit | hit
  · rw [images i] at hit
    exact ex.elim (fun w => write.code p w _ hit) (fun w => frame.code p w _ hit)
  · exact ex.elim (fun w => write.constants p w (.inverse pc hit)) (fun w => frame.constants p w (.inverse pc hit))
  · exact ex.elim (fun w => h.outputLink dst p ⟨w,hit⟩) (fun w => h.stackLink bound p ⟨w,hit⟩)
  · exact ex.elim (fun w => h.separate dst p ⟨w,hit⟩) (fun w => src.apart p ⟨hit,w⟩)

theorem Launch.multiply (h : Launch start a l st s) {r : Slot} (op : st.site.op = .multiply r) :
    CallReady s.rip s a (.multiply r) := by
  have pc : s.rip = (multiplyAnchor start).rip := by
    rw [h.pc,callee,op,Op.x86Delta]
    cases hasADX <;> rfl
  have t := h.storage.data.mul s pc
  have images (i : BlsFp12MulStandard.X86_64.Image) : i.region s = text start (.multiply i) := by
    unfold BlsFp12MulStandard.X86_64.Image.region
    rw [multiply_image_address start s pc i]
    rfl
  have bound : 2920 ≤ 3560 := by decide
  have src := h.readable bound h.arg0
  have rhs : s.regs.get .rsi = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have other := h.readable bound rhs
  have dst := h.arg2 (by simp [Site.arg2,op])
  have diff : (whole (s.regs.get .rdx)).Disjoint (whole (s.regs.get .rsi)) := by
    rw [dst,rhs]
    exact Slot.apart h.storage.valid (h.inputs.second r op).1
  have out := h.readable bound dst
  have write := h.writable dst
  have frame := h.frame bound
  refine ⟨{
    cpu := s, authority := a, pc := rfl, live := h.live
    codeLoaded := fun i => by rw [multiply_image_address start s pc i]; exact h.storage.placed.image (.multiply i)
    executeCode := fun i => by rw [multiply_image_address start s pc i]; exact (h.storage.placed.execute (.multiply i)).code
    codeValid := fun i => by rw [images i]; exact h.storage.code _
    stackAvailable := Nat.le_trans bound h.available, stackAligned := h.alignedSP
    inputAligned := src.aligned, outputAligned := out.aligned
    inputValid := src.valid, outputValid := out.valid, incomingValid := h.validLink
    inputOutput := disjoint_rev (h.separate dst), inputStack := src.apart, outputStack := out.apart
    separated := ?_, returnCanonical := h.returnCanonical
    readInput := src.read, readStack := h.readFrame bound, writeStack := frame.write
    readOutput := out.read, writeOutput := write.write, readIncoming := h.readLink
    readConstants := fun p hit => h.storage.tables p (.multiply pc hit)
    canonicalInput := h.canonical
    otherAligned := other.aligned, otherValid := other.valid, otherOutput := disjoint_rev diff
    otherStack := other.apart, readOther := other.read
    canonicalOther := by change BlsFp12Mul.isCanonical (byteView s.mem) (s.regs.get .rsi)
                         rw [rhs]; exact (h.inputs.second r op).2
    arithmeticValid := t.arithmeticValid
    arithmeticMatch := t.arithmeticMatch
    arithmeticInverse := t.arithmeticInverse
    localExtent := t.localExtent
    localAligned := t.localAligned
    localMatch := t.localMatch
    canonicalTarget := t.canonicalTarget
    canonicalLink := t.canonicalLink
  },rfl,rfl⟩
  intro p ex shared
  rcases shared with ⟨i,hit⟩ | hit | hit | hit
  · rw [images i] at hit
    exact ex.elim (fun w => write.code p w _ hit) (fun w => frame.code p w _ hit)
  · exact ex.elim (fun w => write.constants p w (.multiply pc hit)) (fun w => frame.constants p w (.multiply pc hit))
  · exact ex.elim (fun w => h.outputLink dst p ⟨w,hit⟩) (fun w => h.stackLink bound p ⟨w,hit⟩)
  · rcases hit with hit | hit
    · exact ex.elim (fun w => h.separate dst p ⟨w,hit⟩) (fun w => src.apart p ⟨hit,w⟩)
    · exact ex.elim (fun w => diff p ⟨w,hit⟩) (fun w => other.apart p ⟨hit,w⟩)

end Crypto.BlsFinalExponentiation.X86_64
