import Proofs.BlsFinalExponentiation.ARMGrants

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Crypto.BlsFinalExponentiation.ARM64

open Crypto.BlsFp12Conjugate (Word)
open Crypto.BlsFp12Mul (whole isCanonical)
open Arm64 (State)

variable {base : Word} {l : Layout} {st : Stage} {s : State}

theorem Launch.inverse (h : Launch base l st s) (op : st.site.op = .inverse) :
    CallReady base s (.inverse) := by
  have a := h.storage.placement
  have input := h.readable (n := 2416) (by decide) h.arg0
  have dst : s.readReg64 .x1 = st.site.dst.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have result := h.readable (n := 2416) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 2416) (by decide)
  have pc : s.pc = inverseBase base := by
    rw [h.pc,op]
    rfl
  refine ⟨{ cpu := s
            pc := pc
            live := h.live
            alignedBase := a.invAlignedBase
            validPool := a.invValidPool
            alignedPool := a.invAlignedPool
            alignedPC := four_of_eight _ a.invAlignedBase
            alignedSP := h.alignedSP
            alignedReturn := h.returnAligned
            alignedInput := input.aligned
            alignedOutput := result.aligned
            stackAvailable := Nat.le_trans (by decide) h.available
            validInput := input.valid
            validOutput := result.valid
            inputOutput := disjoint_rev (h.separate dst)
            inputStack := input.apart
            outputStack := result.apart
            validCode := fun i => a.code (.inverse i)
            loaded := fun i => h.storage.loaded (.inverse i)
            validConstants := a.invValidConstants
            alignedConstants := a.invAlignedConstants
            validSquare := a.invValidSquare
            validInverseSquare := a.invValidInverseSquare
            validExponent := a.invValidExponent
            alignedExponent := a.invAlignedExponent
            validOne := a.invValidOne
            validModulus := a.invValidModulus
            noCodeWrite := ?_
            noConstantWrite := ?_
            readInput := input.read
            readOutput := result.read
            writeOutput := out.write
            readStack := h.readFrame (n := 2416) (by decide)
            writeStack := stack.write
            readConstants := fun p hit => h.storage.tables p (.inverse hit)
            canonical := h.canonical
            constantValues := h.storage.data.inv },rfl⟩
  · rintro p (dst | stk) ⟨i,hit⟩
    · exact out.code p dst (.inverse i) hit
    · exact stack.code p stk (.inverse i) hit
  · rintro p (dst | stk) hit
    · exact out.constants p dst (.inverse hit)
    · exact stack.constants p stk (.inverse hit)

theorem Launch.multiply (h : Launch base l st s) {r : Slot} (op : st.site.op = .multiply r) :
    CallReady base s (.multiply r) := by
  have a := h.storage.placement
  have input := h.readable (n := 2992) (by decide) h.arg0
  have dst : s.readReg64 .x2 = st.site.dst.address l := h.arg2 (by simp [Site.arg2, op])
  have arg : s.readReg64 .x1 = r.address l := by
    simpa only [Site.arg1, op, Slot.address] using h.middle
  have other := h.readable (n := 2992) (by decide) arg
  have valid : isCanonical s.mem (s.readReg64 .x1) := by
    rw [arg]
    exact (h.inputs.second r op).2
  have apart : (whole (s.readReg64 .x1)).Disjoint (whole (s.readReg64 .x2)) := by
    rw [arg, dst]
    exact Slot.apart h.storage.valid (Ne.symm (h.inputs.second r op).1)
  have result := h.readable (n := 2992) (by decide) dst
  have out := h.writable dst
  have stack := h.frame (n := 2992) (by decide)
  have pc : s.pc = multiplyBase base := by
    rw [h.pc,op]
    rfl
  refine ⟨{ cpu := s
            pc := pc
            live := h.live
            alignedBase := a.mulAlignedBase
            validPool := a.mulValidPool
            alignedPool := a.mulAlignedPool
            alignedPC := four_of_eight _ a.mulAlignedBase
            alignedSP := h.alignedSP
            alignedReturn := h.returnAligned
            alignedInput := input.aligned
            alignedOutput := result.aligned
            stackAvailable := Nat.le_trans (by decide) h.available
            validInput := input.valid
            validOutput := result.valid
            inputOutput := disjoint_rev (h.separate dst)
            inputStack := input.apart
            outputStack := result.apart
            validCode := fun i => a.code (.multiply i)
            loaded := fun i => h.storage.loaded (.multiply i)
            validConstants := a.mulValidConstants
            alignedConstants := a.mulAlignedConstants
            validSquare := a.mulValidSquare
            validOther := other.valid
            alignedOther := other.aligned
            otherOutput := apart
            otherStack := other.apart
            readOther := other.read
            canonicalOther := valid
            noCodeWrite := ?_
            noConstantWrite := ?_
            readInput := input.read
            readOutput := result.read
            writeOutput := out.write
            readStack := h.readFrame (n := 2992) (by decide)
            writeStack := stack.write
            readConstants := fun p hit => h.storage.tables p (.multiply hit)
            canonical := h.canonical
            constantValues := h.storage.data.mul },rfl⟩
  · rintro p (dst | stk) ⟨i,hit⟩
    · exact out.code p dst (.multiply i) hit
    · exact stack.code p stk (.multiply i) hit
  · rintro p (dst | stk) hit
    · exact out.constants p dst (.multiply hit)
    · exact stack.constants p stk (.multiply hit)

end Crypto.BlsFinalExponentiation.ARM64
