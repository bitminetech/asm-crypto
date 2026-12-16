import Proofs.BlsG2Mul.ARMSelectTrace
import Proofs.BlsG2Mul.ARMChosen
import Proofs.BlsG2Mul.ARMOuterLatch
import Proofs.P256ModPow.ARMPublicFlow

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG2Mul.ARM64
open Crypto.BlsG1Mul.ARM64 (Inspected)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.P256.ModPow.ARM64 (PublicFlow paired_flow operations)
open Crypto.Poly1305.ARM64 (emptyEvents nextEvent)

private def probeFlow : PublicFlow := [
  (.bitfield .W64 .UBFM .x9 .x21 6 63, [9#5, 22#5]),
  (.ldr .W64 .X64 false .x10 (.RegOffset .x22 .x9 .UXTX 3), [])]
private def shift : Arm64.Instr := .dataProc2 .W64 .LSRV .x10 .x10 .x21

theorem inspect_public {s t : State} (i : Fin 256)
    (readS : s.mem.canRead (scalarAddr s i) 8 = true)
    (readT : t.mem.canRead (scalarAddr t i) 8 = true)
    (pc : s.pc = t.pc) (stack : s.sp = t.sp) (pointers : s.readReg64 .x22 = t.readReg64 .x22)
    (sIndex : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (tIndex : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (sLive : s.status = .Running) (tLive : t.status = .Running) :
    decodedEvents examineBit s = decodedEvents examineBit t := by
  let a := runDecoded (operations probeFlow) s
  let b := runDecoded (operations probeFlow) t
  have sa := inspect_effect s i sIndex readS
  have tb := inspect_effect t i tIndex readT
  have aliveS : a.status = .Running := sa.status.trans sLive
  have aliveT : b.status = .Running := tb.status.trans tLive
  have common : PublicRegisters [22#5, 21#5] s t := by
    refine ⟨pc, stack, ?_⟩
    intro r h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl
    · exact pointers
    · exact sIndex.trans tIndex.symm
  obtain ⟨trace, after⟩ := paired_flow probeFlow common (fun h => by cases h) (by decide +kernel) aliveS aliveT
  have shiftSame : instructionObservation shift a = instructionObservation shift b := by
    change (⟨a.pc, a.pc + 4#64, a.sp, a.sp, []⟩ : InstructionObservation) =
      ⟨b.pc, b.pc + 4#64, b.sp, b.sp, []⟩
    rw [after.pc, after.stack]
  rw [show examineBit = operations probeFlow ++ [shift] from rfl, decodedEvents_append, decodedEvents_append]
  change decodedEvents (operations probeFlow) s ++ [instructionObservation shift a] =
    decodedEvents (operations probeFlow) t ++ [instructionObservation shift b]
  rw [trace, shiftSame]

theorem setup_observes (s : State) : decodedEvents setupCode s = emptyEvents s.pc s.sp 3 := by
  simp (config := {decide := true}) [setupCode, emptyEvents, nextEvent, decodedEvents, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execMoveWide,
    Arm64.execAddSubImm, Arm64.evalAddSub, Arm64.State.writeReg, Arm64.State.readReg,
    Arm64.State.advancePC, Arm64.State.writeReg64, BitVec.add_assoc, List.range_succ, BitVec.ofNat_add]

def outerLatchEvents (pc sp : BitVec 64) (i : Fin 256) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, if 0 < i.val then pc - 212#64 else pc + 8#64, sp, sp, []⟩]

theorem outerLatch_observes (s : State) (i : Fin 256)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    decodedEvents mulLatch s = outerLatchEvents s.pc s.sp i := by
  let arithmetic : Arm64.Instr := .addSubImm .W64 .SUBS .x21 .x21 1#12 false
  let branch : Arm64.Instr := .bCond .GE (-216#64)
  let ready := execute arithmetic s
  have final := mulLatch_effect s i counter
  have nextPC : ready.pc = s.pc + 4#64 := rfl
  have nextSP : ready.sp = s.sp := rfl
  change [instructionObservation arithmetic s, instructionObservation branch ready] = _
  change [InstructionObservation.mk s.pc ready.pc s.sp ready.sp [],
    InstructionObservation.mk ready.pc (afterMulLatch s).pc ready.sp (afterMulLatch s).sp []] = _
  rw [nextPC, nextSP, final.pc, final.sp]
  rfl

theorem chosen_public {s t : State} (i : Fin 256)
    (readS : s.mem.canRead (scalarAddr s i) 8 = true)
    (readT : t.mem.canRead (scalarAddr t i) 8 = true)
    (accessS : ∀ j, j < 36 →
      s.mem.canRead (s.sp + 288#64 + offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20 + offset j) 8 = true ∧
      s.mem.canWrite (s.sp + 288#64 + offset j) 8 = true)
    (accessT : ∀ j, j < 36 →
      t.mem.canRead (t.sp + 288#64 + offset j) 8 = true ∧
      t.mem.canRead (t.readReg64 .x20 + offset j) 8 = true ∧
      t.mem.canWrite (t.sp + 288#64 + offset j) 8 = true)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (scalar : s.readReg64 .x22 = t.readReg64 .x22)
    (point : s.readReg64 .x20 = t.readReg64 .x20)
    (si : s.readReg64 .x21 = BitVec.ofNat 64 i.val) (ti : t.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (sl : s.status = .Running) (tl : t.status = .Running) :
    chosenEvents s = chosenEvents t := by
  have a : Inspected s (examined s) i := inspect_effect s i si readS
  have b : Inspected t (examined t) i := inspect_effect t i ti readT
  have x : SetupView (examined s) (prepared s) := setup_effect (examined s)
  have y : SetupView (examined t) (prepared t) := setup_effect (examined t)
  have epc : (examined s).pc = (examined t).pc := by rw [a.pc, b.pc, pc]
  have esp : (examined s).sp = (examined t).sp := by rw [a.stack, b.stack, sp]
  have mpc : (prepared s).pc = (prepared t).pc := by rw [x.pc, y.pc, epc]
  have msp : (prepared s).sp = (prepared t).sp := by rw [x.stack, y.stack, esp]
  have mscratch : (prepared s).readReg64 .x14 = (prepared t).readReg64 .x14 := by
    rw [x.scratch, y.scratch, esp]
  have mpoint : (prepared s).readReg64 .x20 = (prepared t).readReg64 .x20 := by
    rw [x.point, y.point, a.point, b.point, point]
  have ready {u : State} (index : u.readReg64 .x21 = BitVec.ofNat 64 i.val)
      (read : u.mem.canRead (scalarAddr u i) 8 = true)
      (access : ∀ j, j < 36 →
        u.mem.canRead (u.sp + 288#64 + offset j) 8 = true ∧
        u.mem.canRead (u.readReg64 .x20 + offset j) 8 = true ∧
        u.mem.canWrite (u.sp + 288#64 + offset j) 8 = true) :
      (prepared u).readReg64 .x10 = (if scalarBit u i then 1#64 else 0#64) ∧
      (prepared u).readReg64 .x13 = offset 0 ∧
      ∀ j, j < 36 →
        (prepared u).mem.canRead ((prepared u).readReg64 .x14 + offset j) 8 = true ∧
        (prepared u).mem.canRead ((prepared u).readReg64 .x20 + offset j) 8 = true ∧
        (prepared u).mem.canWrite ((prepared u).readReg64 .x14 + offset j) 8 = true := by
    have v : Inspected u (examined u) i := inspect_effect u i index read
    have w : SetupView (examined u) (prepared u) := setup_effect (examined u)
    refine ⟨?_, ?_, ?_⟩
    · rw [w.bit, v.value]; rfl
    · simpa [offset] using w.cursor
    · intro j hj
      simpa only [w.mem, v.memory, w.scratch, v.stack, w.point, v.point] using access j hj
  have rS := ready si readS accessS
  have rT := ready ti readT accessT
  unfold chosenEvents
  rw [inspect_public i readS readT pc sp scalar si ti sl tl,
    setup_observes, setup_observes, epc, esp,
    selectSteps_public (prepared s) (prepared t) (scalarBit s i) (scalarBit t i)
      rS.1 rT.1 rS.2.1 rT.2.1 rS.2.2 rT.2.2 mpc msp mscratch mpoint 36 (by decide)]

#print axioms chosen_public
#print axioms inspect_public
#print axioms setup_observes
#print axioms outerLatch_observes
end Crypto.BlsG2Mul.ARM64
