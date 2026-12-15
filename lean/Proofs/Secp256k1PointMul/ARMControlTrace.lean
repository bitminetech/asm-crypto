import Proofs.Secp256k1PointMul.ARMSelectTrace
import Proofs.P256ModPow.ARMPublicFlow

namespace Crypto.Secp256k1.PointMul.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow paired_flow operations)
open Crypto.Poly1305.ARM64 (emptyEvents nextEvent)

set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

private def probeFlow : PublicFlow := [
  (.bitfield .W64 .UBFM .x9 .x21 6 63, [9#5, 20#5]),
  (.ldr .W64 .X64 false .x10 (.RegOffset .x20 .x9 .UXTX 3), [])]

private def shift : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

theorem inspect_pair {s t : State} (i : Fin 256) (left : WithScalar s) (right : WithScalar t)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (pointers : s.readReg64 .x20 = t.readReg64 .x20)
    (sIndex : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (tIndex : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (sLive : s.status = .Running) (tLive : t.status = .Running) :
    decodedEvents examineBit s = decodedEvents examineBit t := by
  let readS := runDecoded (operations probeFlow) s
  let readT := runDecoded (operations probeFlow) t
  have a := inspect_effect s i sIndex (left.read_word i)
  have b := inspect_effect t i tIndex (right.read_word i)
  have aliveS : readS.status = .Running := a.status.trans sLive
  have aliveT : readT.status = .Running := b.status.trans tLive
  have common : PublicRegisters [20#5, 21#5] s t := by
    refine ⟨pc, stack, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pointers
    · exact sIndex.trans tIndex.symm
  obtain ⟨trace, after⟩ := paired_flow probeFlow common (fun h => by cases h) (by decide +kernel) aliveS aliveT
  have shiftSame : instructionObservation shift readS = instructionObservation shift readT := by
    change (⟨readS.pc, readS.pc + 4#64, readS.sp, readS.sp, []⟩ : InstructionObservation) =
      ⟨readT.pc, readT.pc + 4#64, readT.sp, readT.sp, []⟩
    rw [after.pc, after.stack]
  rw [show examineBit = operations probeFlow ++ [shift] from rfl, decodedEvents_append, decodedEvents_append]
  change decodedEvents (operations probeFlow) s ++ [instructionObservation shift readS] =
    decodedEvents (operations probeFlow) t ++ [instructionObservation shift readT]
  rw [trace, shiftSame]

theorem mask_observes (s : State) :
    decodedEvents maskCode s = emptyEvents s.pc s.sp 4 := by
  simp (config := {decide := true}) [maskCode, emptyEvents, nextEvent, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.execAddSubShift, Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg,
    Arm64.State.readReg, Arm64.shiftVal, Arm64.shift64, Arm64.State.advancePC, Arm64.State.writeReg64,
    BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

def latchEvents (pc sp : BitVec 64) (i : Fin 256) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, if 0 < i.val then pc - 92#64 else pc + 8#64, sp, sp, []⟩]

theorem latch_observes (s : State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    decodedEvents mulLatch s = latchEvents s.pc s.sp i := by
  let arithmetic : Arm64.Instr := .addSubImm .W64 .SUBS .x21 .x21 1#12 false
  let branch : Arm64.Instr := .bCond .GE (-96#64)
  let ready := execute arithmetic s
  have final := mulLatch_effect s i counter
  have nextPC : ready.pc = s.pc + 4#64 := rfl
  have nextSP : ready.sp = s.sp := rfl
  change [instructionObservation arithmetic s, instructionObservation branch ready] = _
  change [InstructionObservation.mk s.pc ready.pc s.sp ready.sp [],
    InstructionObservation.mk ready.pc (afterMulLatch s).pc ready.sp (afterMulLatch s).sp []] = _
  rw [nextPC, nextSP, final.pc, final.sp]
  rfl

private theorem mask_ready {base : BitVec 64} {s : State} (w : Work base s) (scalar : WithScalar s) (i : Fin 256)
    (pc : s.pc = base + 188#64) (ix : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    SelectInput (masked s) (!(scalarValue s).testBit i.val) := by
  have a := inspect_effect s i ix (scalar.read_word i)
  have b := mask_effect (examined s)
  have first := inspect_replay i pc (w.loaded .main) w.active ix (scalar.read_word i)
  have nextPC : (examined s).pc = base + 200#64 := by rw [show (examined s).pc = _ from a.pc, pc, BitVec.add_assoc]; rfl
  have second := mask_replay nextPC (first.keeps_code (w.loaded .main)) (a.status.trans w.active)
  have work := w.kept (first.append second) (b.stack.trans a.stack) (b.status.trans (a.status.trans w.active))
    (fun p _ => congrArg (fun m : Arm64.Memory => m.cells p) (b.mem.trans a.memory))
  have bit : (masked s).readReg64 .x10 = if !(scalarValue s).testBit i.val then -1#64 else 0#64 := by
    rw [show (masked s).readReg64 .x10 = _ from b.mask, show ((examined s).readReg64 .x10).getLsbD 0 = _ from a.value]
    rfl
  exact select_input work _ b.cursor bit b.alternate

theorem selectRound_pair {base : BitVec 64} {s t : State} (i : Fin 256)
    (ws : Work base s) (wt : Work base t) (ss : WithScalar s) (st : WithScalar t)
    (ps : s.pc = base + 188#64) (pt : t.pc = base + 188#64) (sp : s.sp = t.sp)
    (ptr : s.readReg64 .x20 = t.readReg64 .x20)
    (si : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (ti : t.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    selectRoundEvents s = selectRoundEvents t := by
  have a := inspect_effect s i si (ss.read_word i)
  have b := inspect_effect t i ti (st.read_word i)
  have x : MaskView (examined s) (masked s) := mask_effect _
  have y : MaskView (examined t) (masked t) := mask_effect _
  have inspectPC : (examined s).pc = (examined t).pc := a.pc.trans
    ((congrArg (fun q => q + 12#64) (ps.trans pt.symm)).trans b.pc.symm)
  have inspectSP : (examined s).sp = (examined t).sp := a.stack.trans (sp.trans b.stack.symm)
  have maskedPC : (masked s).pc = (masked t).pc := x.pc.trans
    ((congrArg (fun q => q + 16#64) inspectPC).trans y.pc.symm)
  have maskedSP : (masked s).sp = (masked t).sp := x.stack.trans (inspectSP.trans y.stack.symm)
  have sReady := mask_ready ws ss i ps si
  have tReady := mask_ready wt st i pt ti
  have sSelected : SelectPrefixView (masked s) (chosen s) 12 (!(scalarValue s).testBit i.val) :=
    selectPrefix_effect _ _ sReady 12 (by decide)
  have tSelected : SelectPrefixView (masked t) (chosen t) 12 (!(scalarValue t).testBit i.val) :=
    selectPrefix_effect _ _ tReady 12 (by decide)
  have lhsIndex := sSelected.index.trans (x.index.trans (a.counter.trans si))
  have rhsIndex := tSelected.index.trans (y.index.trans (b.counter.trans ti))
  have selectPC : (chosen s).pc = (chosen t).pc := sSelected.pc.trans
    ((congrArg (fun q => q + if 12 < 12 then 0#64 else 36#64) maskedPC).trans tSelected.pc.symm)
  have selectSP : (chosen s).sp = (chosen t).sp := sSelected.stack.trans (maskedSP.trans tSelected.stack.symm)
  unfold selectRoundEvents
  rw [inspect_pair i ss st (ps.trans pt.symm) sp ptr si ti ws.active wt.active,
    mask_observes, mask_observes, inspectPC, inspectSP,
    select_pair sReady tReady maskedPC maskedSP 12 (by decide),
    latch_observes _ i lhsIndex, latch_observes _ i rhsIndex, selectPC, selectSP]

end Crypto.Secp256k1.PointMul.ARM64
