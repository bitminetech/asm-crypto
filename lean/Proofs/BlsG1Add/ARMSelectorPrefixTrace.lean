import Proofs.BlsG1Add.ARMSelectorScanTrace
import Proofs.BlsG1Add.ARMInfinityTrace
import Proofs.BlsG1Add.ARMSelectorInit

set_option autoImplicit false
set_option maxRecDepth 26000
set_option maxHeartbeats 10000000
set_option linter.unusedSimpArgs false

namespace Crypto.BlsG1Add.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (addImm Replay)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsG1Double.ARM64 (observation)

def predicateEvents (pc sp first second work : Word) : List InstructionObservation :=
  equalityEvents pc sp (work+192#64) (work+240#64) ++
  equalityEvents (pc+92#64) sp (work+96#64) (work+144#64) ++
  infinityEvents (pc+184#64) sp (second+96#64) ++
  infinityEvents (pc+236#64) sp (first+96#64)

theorem predicate_trace (s : State) (read : PredicateRights s) :
    decodedEvents predicateCode s =
      predicateEvents s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1) (s.readReg64 .x3) := by
  let a := runDecoded eqS s
  let b := runDecoded eqU a
  let c := runDecoded infQ b
  let d := runDecoded infP c
  have effectA : ScanEffect s a 92#64 := equality_scan_effect s 192#12 240#12 4#5 (by decide) read.s₁ read.s₂
  have fa := equal_s_frame s
  have a0 : a.readReg64 .x0 = s.readReg64 .x0 := fa.regs 0#5 (by decide)
  have a1 : a.readReg64 .x1 = s.readReg64 .x1 := fa.regs 1#5 (by decide)
  have a3 : a.readReg64 .x3 = s.readReg64 .x3 := fa.regs 3#5 (by decide)
  have u₁ : Reads a.mem (a.readReg64 .x3+96#64) := by
    rw [effectA.mem, a3]
    exact read.u₁
  have u₂ : Reads a.mem (a.readReg64 .x3+144#64) := by
    rw [effectA.mem, a3]
    exact read.u₂
  have effectB : ScanEffect a b 92#64 := equality_scan_effect a 96#12 144#12 5#5 (by decide) u₁ u₂
  have fb := equal_u_frame a
  have b0 : b.readReg64 .x0 = a.readReg64 .x0 := fb.regs 0#5 (by decide)
  have b1 : b.readReg64 .x1 = a.readReg64 .x1 := fb.regs 1#5 (by decide)
  have b4 : b.readReg64 .x4 = a.readReg64 .x4 := fb.regs 4#5 (by decide)
  have z₂ : Reads b.mem (b.readReg64 .x1+96#64) := by
    rw [effectB.mem, effectA.mem, b1, a1]
    exact read.z₂
  have effectC : ScanEffect b c 52#64 := infinity_scan_effect b true 6#5 (by decide) z₂
  have fc := second_infinity_frame b
  have c0 : c.readReg64 .x0 = b.readReg64 .x0 := fc.regs 0#5 (by decide)
  have c4 : c.readReg64 .x4 = b.readReg64 .x4 := fc.regs 4#5 (by decide)
  have c5 : c.readReg64 .x5 = b.readReg64 .x5 := fc.regs 5#5 (by decide)
  have z₁ : Reads c.mem (c.readReg64 .x0+96#64) := by
    rw [effectC.mem, effectB.mem, effectA.mem, c0, b0, a0]
    exact read.z₁
  have effectD : ScanEffect c d 52#64 := infinity_scan_effect c false 7#5 (by decide) z₁
  have fd := first_infinity_frame c
  have d4 : d.readReg64 .x4 = c.readReg64 .x4 := fd.regs 4#5 (by decide)
  have d5 : d.readReg64 .x5 = c.readReg64 .x5 := fd.regs 5#5 (by decide)
  have d6 : d.readReg64 .x6 = c.readReg64 .x6 := fd.regs 6#5 (by decide)

  have pA : decodedEvents eqS s = equalityEvents s.pc s.sp (s.readReg64 .x3+192#64) (s.readReg64 .x3+240#64) :=
    equality_scan_trace s 192#12 240#12 4#5 (by decide) read.s₁ read.s₂
  have pB : decodedEvents eqU a = equalityEvents a.pc a.sp (a.readReg64 .x3+96#64) (a.readReg64 .x3+144#64) :=
    equality_scan_trace a 96#12 144#12 5#5 (by decide) u₁ u₂
  have pC : decodedEvents infQ b = infinityEvents b.pc b.sp (b.readReg64 .x1+96#64) :=
    infinity_scan_trace b true 6#5 (by decide) z₂
  have pD : decodedEvents infP c = infinityEvents c.pc c.sp (c.readReg64 .x0+96#64) :=
    infinity_scan_trace c false 7#5 (by decide) z₁
  unfold predicateCode predicateEvents
  simp only [decodedEvents_append, Crypto.Poly1305.ARM64.run_append]
  change decodedEvents eqS s ++ decodedEvents eqU a ++ decodedEvents infQ b ++ decodedEvents infP c = _
  rw [pA, pB, pC, pD, effectC.pc, effectB.pc, effectA.pc, effectC.sp, effectB.sp, effectA.sp,
    a3]
  rw [c0, b0, a0, b1, a1]
  simp only [BitVec.add_assoc]
  rfl

theorem pool_trace (s : State) :
    decodedEvents poolLoad s =
      [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [], observation (s.pc+8#64) s.sp []] := by
  simp (config := {decide := true}) [poolLoad, decodedEvents, observation, instructionObservation,
    addImm, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, BitVec.add_assoc]

theorem setup_trace (s : State) :
    decodedEvents loopSetup s =
      [observation s.pc s.sp [], observation (s.pc+4#64) s.sp [],
       observation (s.pc+8#64) s.sp [], observation (s.pc+12#64) s.sp []] := by
  simp (config := {decide := true}) [loopSetup, decodedEvents, observation, instructionObservation,
    addImm, dataAccesses, Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub,
    Arm64.execMoveWide, Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, BitVec.add_assoc]

end Crypto.BlsG1Add.ARM64
