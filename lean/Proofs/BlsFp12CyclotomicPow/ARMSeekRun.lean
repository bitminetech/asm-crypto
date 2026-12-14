import Proofs.BlsFp12CyclotomicPow.ARMRound

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 4500000

namespace Crypto.BlsFp12CyclotomicPow.ARM64

open Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate (Word)
open Crypto.Poly1305.ARM64 (run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame preservesRegisters)
open Crypto.BlsFp12Mul (values fromFp12)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

private theorem scan_frame (s : Arm64.State) :
    let out := runDecoded scanInit s
    out.mem = s.mem ∧ out.sp = s.sp ∧ out.status = s.status ∧ out.pc = s.pc + 12#64 := by
  simp (config := {decide := true}) [scanInit, runDecoded, Arm64.execInstWithSvc, Arm64.execDataProc1,
    Arm64.execMoveWide, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

def seekEvents (pc sp : Word) (top : Nat) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
   ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
   ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
   ⟨pc + 12#64, pc + (if top = 0 then 92#64 else 16#64), sp, sp, []⟩]

private theorem scan_events (s : Arm64.State) :
    decodedEvents scanInit s =
      [⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 4#64, s.pc + 8#64, s.sp, s.sp, []⟩,
       ⟨s.pc + 8#64, s.pc + 12#64, s.sp, s.sp, []⟩] := by
  simp [scanInit, decodedEvents, instructionObservation, dataAccesses, Arm64.execInstWithSvc,
    Arm64.execDataProc1, Arm64.execMoveWide, Arm64.execAddSubShift, Arm64.evalAddSub,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.State.advancePC, Arm64.State.setPState,
    Arm64.shiftVal, Arm64.shift64, BitVec.add_assoc]

theorem seek_rounds {base : Word} {c : Invocation base} {s : Arm64.State}
    (ctx : Context c s) (seed : PositiveSeed c s) (nonzero : exponent c.cpu ≠ 0#64) :
    LinkedExecution base s (seekEvents s.pc s.sp (topBit (exponent c.cpu))) (runDecoded seek s) ∧
      (if topBit (exponent c.cpu) = 0 then LoopDone c (runDecoded seek s)
        else LoopHead c (runDecoded seek s) (topBit (exponent c.cpu) - 1)) := by
  let mid := runDecoded scanInit s
  let out := runDecoded seek s
  have staged := scan_frame s
  have midLive : mid.status = .Running := staged.2.2.1.trans seed.regs.live
  have midPc : mid.pc = base + 264#64 := by
    rw [show mid.pc = _ from staged.2.2.2, seed.pc, BitVec.add_assoc]
    rfl
  have resolved : out = if Arm64.ConditionHolds .LT mid.pstate then mid.setPC (mid.pc + 80#64)
      else mid.advancePC := by
    change runDecoded (scanInit ++ [.bCond .LT 80#64]) s = _
    rw [run_append]
    rfl
  have keptMem : out.mem = s.mem := by rw [resolved]; split <;> exact staged.1
  have keptSp : out.sp = s.sp := by rw [resolved]; split <;> exact staged.2.1
  have live : out.status = .Running := by rw [resolved]; split <;> exact midLive
  have first := fragment_exact (offset := 252) ctx straight_line_fragments.2.2.2.2.1 seed.pc midLive
  have branch := wrapper_step (offset := 264) midPc (by decide) midLive ((ctx.advance first).code .wrapper)
    branch_sites.2.2.2.1 (.localStep (by decide)) live
  have path : LinkedExecution base s (decodedEvents scanInit s ++ [instructionObservation (.bCond .LT 80#64) mid]) out := by
    change LinkedExecution base s _ (runDecoded (scanInit ++ [.bCond .LT 80#64]) s)
    rw [run_append]
    exact first.append branch
  have effect := seek_effect s (fun h => nonzero (seed.regs.exp.symm.trans h))
  rw [seed.regs.exp] at effect
  have lastObs : instructionObservation (.bCond .LT 80#64) mid =
      ⟨s.pc + 12#64, s.pc + (if topBit (exponent c.cpu) = 0 then 92#64 else 16#64), s.sp, s.sp, []⟩ := by
    have last : out = runDecoded [.bCond .LT 80#64] mid := by
      change runDecoded (scanInit ++ [.bCond .LT 80#64]) s = _
      rw [run_append]
    change (⟨mid.pc, (runDecoded [.bCond .LT 80#64] mid).pc, mid.sp,
      (runDecoded [.bCond .LT 80#64] mid).sp, []⟩ : InstructionObservation) = _
    rw [← last, show mid.pc = _ from staged.2.2.2, show mid.sp = _ from staged.2.1,
      keptSp, show out.pc = _ from effect.1]
  rw [scan_events, lastObs] at path
  rw [seed.pc] at effect
  let keep := fun r : Nat => r == 18 || r == 19 || r == 20 || r == 21
  have safe : seek.all (preservesRegisters keep) = true := by decide +kernel
  have saved := decoded_register_frame keep seek s safe
  have ready : LoopRegisters c out :=
    ⟨(saved.regs 19#5 rfl).trans seed.regs.dst, (saved.regs 20#5 rfl).trans seed.regs.src,
      (saved.regs 21#5 rfl).trans seed.regs.exp, keptSp.trans seed.regs.stack,
      by rw [keptSp]; exact seed.regs.aligned,
      by unfold Arm64.State.spAligned; rw [keptSp]; exact seed.regs.stackAligned, live, seed.regs.saved.trans (SavesFrame.of_memory keptMem),
      seed.regs.platform.trans (platform_of_frame keep rfl safe)⟩
  have top_lt := top_in_word (exponent c.cpu) nonzero
  have topVal := prefix_top (exponent c.cpu) nonzero
  refine ⟨path, ?_⟩
  by_cases zero : topBit (exponent c.cpu) = 0
  · rw [if_pos zero]
    refine ⟨?_, ready, ?_⟩
    · simpa [zero, BitVec.add_assoc] using effect.1
    · unfold resultValue
      rw [keptMem]
      have power : (exponent c.cpu).toNat = 1 := by
        rw [zero, prefix_zero] at topVal
        exact topVal
      simpa [power] using seed.value
  · rw [if_neg zero]
    refine ⟨?_, ready, ?_, by omega, ?_⟩
    · simpa [zero, BitVec.add_assoc] using effect.1
    · rw [effect.2]
      have greater : 1 ≤ topBit (exponent c.cpu) := by omega
      rw [BlsFp12CyclotomicPow.topBit] at greater ⊢
      rw [BitVec.ofNat_sub_ofNat_of_le (w := 64) _ 1 (by decide) greater]
    · unfold resultValue
      rw [keptMem, show topBit (exponent c.cpu) - 1 + 1 = topBit (exponent c.cpu) by omega, topVal, pow_one]
      exact seed.value

end Crypto.BlsFp12CyclotomicPow.ARM64
