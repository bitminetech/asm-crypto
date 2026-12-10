import Proofs.BlsG1Uncompress.ARMRun
import Proofs.BlsG1Uncompress.ARMDispatch

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint stackRegion_slice)

def workingStack (s : State) : Address := s.sp - 304#64

def parserFrame (s : State) : Region := regionSlice (frame s) 960 176

def sqrtFrame (s : State) : Region := regionSlice (frame s) 0 1136

theorem x_base (s : State) : (xArea s).base = workingStack s := by
  rw [xArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  rfl

theorem y_base (s : State) : (yArea s).base = workingStack s + 48#64 := by
  rw [yArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem z_base (s : State) : (zArea s).base = workingStack s + 96#64 := by
  rw [zArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem rhs_base (s : State) : (rhsArea s).base = workingStack s + 144#64 := by
  rw [rhsArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

theorem sign_base (s : State) : (signArea s).base = workingStack s + 192#64 := by
  rw [signArea, frame, stackRegion_slice _ _ _ _ (by decide)]
  unfold workingStack
  bv_omega

structure ParserGeometry (origin entry : State) : Prop where
  source : Crypto.BlsFpFromBytes.StandardARM64.inputRegion entry = rhsArea origin
  destination : Crypto.BlsFpFromBytes.StandardARM64.outputRegion entry = xArea origin
  stack : Crypto.BlsFpFromBytes.StandardARM64.stackRegion entry = parserFrame origin

theorem parser_geometry {base : Address} {origin s : State}
    (here : s.pc = base + BitVec.ofNat 64 CallSite.parse.start)
    (stack : s.sp = workingStack origin) : ParserGeometry origin (entered .parse s) := by
  have call := entered_effect .parse base s here
  constructor
  · change (⟨(entered .parse s).readReg64 .x0, 48⟩ : Region) = _
    rw [call.first]
    change (⟨s.sp + 144#64, 48⟩ : Region) = _
    rw [stack]
    change (⟨workingStack origin + 144#64, 48⟩ : Region) = ⟨(rhsArea origin).base, 48⟩
    rw [rhs_base]
  · change (⟨(entered .parse s).readReg64 .x1, 48⟩ : Region) = _
    rw [call.second]
    change (⟨s.sp, 48⟩ : Region) = _
    rw [stack]
    change (⟨workingStack origin, 48⟩ : Region) = ⟨(xArea origin).base, 48⟩
    rw [x_base]
  · rw [Crypto.BlsFpFromBytes.StandardARM64.stackRegion, call.stack, stack, workingStack,
      BitVec.sub_sub, parserFrame, frame, stackRegion_slice _ _ _ _ (by decide)]
    rfl

structure SqrtGeometry (origin entry : State) : Prop where
  source : Crypto.BlsFpSqrt.ARM64.Standard.inputArea entry = rhsArea origin
  destination : Crypto.BlsFpSqrt.ARM64.Standard.outputArea entry = yArea origin
  stack : Crypto.BlsFpSqrt.ARM64.Standard.frame entry = sqrtFrame origin

theorem sqrt_geometry {base : Address} {origin s : State}
    (here : s.pc = base + BitVec.ofNat 64 CallSite.sqrt.start)
    (stack : s.sp = workingStack origin) : SqrtGeometry origin (entered .sqrt s) := by
  have call := entered_effect .sqrt base s here
  constructor
  · change (⟨(entered .sqrt s).readReg64 .x0, 48⟩ : Region) = _
    rw [call.first]
    change (⟨s.sp + 144#64, 48⟩ : Region) = _
    rw [stack]
    change (⟨workingStack origin + 144#64, 48⟩ : Region) = ⟨(rhsArea origin).base, 48⟩
    rw [rhs_base]
  · change (⟨(entered .sqrt s).readReg64 .x1, 48⟩ : Region) = _
    rw [call.second]
    change (⟨s.sp + 48#64, 48⟩ : Region) = _
    rw [stack]
    change (⟨workingStack origin + 48#64, 48⟩ : Region) = ⟨(yArea origin).base, 48⟩
    rw [y_base]
  · change (⟨(entered .sqrt s).sp - 1136#64, 1136⟩ : Region) = _
    rw [call.stack, stack, workingStack, BitVec.sub_sub, sqrtFrame, frame,
      stackRegion_slice _ _ _ _ (by decide)]
    rfl

end Crypto.BlsG1Uncompress.ARM64
