import Proofs.Ed25519PublicKey.ARM64PointMulOutput
import Proofs.Ed25519PublicKey.ARM64SnapshotTrace

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation runDecoded dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Poly1305.ARM64 (run_append)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem mulOutputCoordinate_observations (s : Arm64.State) (i : Fin 4)
    (ready : MulCopyCoordinateAccess s i) :
    decodedEvents (mulOutputCoordinate i.val) s =
      snapshotEvents s.pc s.sp (mulSource s i.val) (mulDest s i.val) := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
    exact (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [mulSource, mulDest, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [decodedEvents, snapshotEvents, instructionObservation, dataAccesses,
    mulOutputCoordinate, mulSource, mulDest, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, off, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem mulOutputCoordinate_status (s : Arm64.State) (i : Fin 4)
    (ready : MulCopyCoordinateAccess s i) :
    (runDecoded (mulOutputCoordinate i.val) s).status = s.status := by
  have r0 := ready.read 0
  have r1 := ready.read 1
  have r2 := ready.read 2
  have r3 := ready.read 3
  have w0 := ready.write 0
  have w1 := ready.write 1
  have w2 := ready.write 2
  have w3 := ready.write 3
  have off : (BitVec.ofNat 12 (32 * i.val)).zeroExtend 64 = BitVec.ofNat 64 (32 * i.val) := by
    exact (show ∀ j : Fin 4, (BitVec.ofNat 12 (32 * j.val)).zeroExtend 64 =
      BitVec.ofNat 64 (32 * j.val) by decide +kernel) i
  simp (config := {decide := true}) [mulSource, mulDest, Arm64.State.readReg64, Arm64.RegFile.read,
    BitVec.add_assoc] at r0 r1 r2 r3 w0 w1 w2 w3
  simp (config := {decide := true}) [runDecoded,
    mulOutputCoordinate, mulSource, mulDest, Arm64.execInstWithSvc, Arm64.execLdp, Arm64.execStp,
    Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add, Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.evalAddrMode, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.readReg, Arm64.RegFile.read,
    Arm64.RegFile.write, Arm64.State.advancePC, Arm64.State.setMem, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, off, r0, r1, r2, r3, w0, w1, w2, w3, BitVec.add_assoc]

private theorem mulCopyPrefix_code (s : Arm64.State) (n : Nat) :
    mulCopyPrefix s n = runDecoded ((List.range n).flatMap mulOutputCoordinate) (mulCopyReady s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [mulCopyPrefix, ih, List.range_succ, List.flatMap_append, run_append]
    simp

private theorem mulOutputCoordinate_observedCursor (s : Arm64.State) (i : Fin 4)
    (ready : MulCopyCoordinateAccess s i) :
    (runDecoded (mulOutputCoordinate i.val) s).pc = s.pc + 24#64 ∧
      (runDecoded (mulOutputCoordinate i.val) s).sp = s.sp := by
  have seq := mulOutputCoordinate_observations s i ready
  have stack := (mulOutputCoordinate_effect s i ready).stack
  refine ⟨?_, stack⟩
  have last : (decodedEvents (mulOutputCoordinate i.val) s)[5]?.map InstructionObservation.nextPC =
      some (s.pc + 24#64) := by rw [seq]; rfl
  change some (runDecoded (mulOutputCoordinate i.val) s).pc = some (s.pc + 24#64) at last
  exact Option.some.inj last

private theorem copySetup_cursor (s : Arm64.State) :
    (mulCopyReady s).pc = s.pc + 4#64 ∧ (mulCopyReady s).status = s.status := ⟨rfl, rfl⟩

theorem mulOutputCode_cursorStatus (s : Arm64.State) (access : MulOutputCopyAccess s) :
    (runDecoded mulOutputCode s).pc = s.pc + 100#64 ∧ (runDecoded mulOutputCode s).status = s.status := by
  have calcPrefix : ∀ n ≤ 4, (mulCopyPrefix s n).pc = s.pc + BitVec.ofNat 64 (4 + 24 * n) ∧
      (mulCopyPrefix s n).status = s.status := by
    intro n bound
    induction n with
    | zero => exact copySetup_cursor s
    | succ n ih =>
      let i : Fin 4 := ⟨n, by omega⟩
      obtain ⟨priorPC, priorStatus⟩ := ih (by omega)
      have step := mulOutputCoordinate_observedCursor _ i (access.coordinate i)
      refine ⟨?_, (mulOutputCoordinate_status _ i (access.coordinate i)).trans priorStatus⟩
      rw [mulCopyPrefix, show (runDecoded (mulOutputCoordinate n) (mulCopyPrefix s n)).pc = _ from step.1,
        priorPC, BitVec.add_assoc, ← show BitVec.ofNat 64 24 = 24#64 from rfl,
        ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_assoc]
  rw [mulOutput_shape]
  exact calcPrefix 4 (by decide)

set_option maxRecDepth 8192 in
theorem mulOutputCode_tracePublic {s t : Arm64.State}
    (left : MulOutputCopyAccess s) (right : MulOutputCopyAccess t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (dst : s.readReg64 .x19 = t.readReg64 .x19) :
    decodedEvents mulOutputCode s = decodedEvents mulOutputCode t := by
  have steps : ∀ n ≤ 4, let code := (List.range n).flatMap mulOutputCoordinate
      decodedEvents code (mulCopyReady s) = decodedEvents code (mulCopyReady t) ∧
        (mulCopyPrefix s n).pc = (mulCopyPrefix t n).pc ∧
        (mulCopyPrefix s n).sp = (mulCopyPrefix t n).sp := by
    intro n bound
    induction n with
    | zero => exact ⟨rfl, congrArg (· + 4#64) pc, sp⟩
    | succ n ih =>
      let j : Fin 4 := ⟨n, by omega⟩
      obtain ⟨prefixEvents, p, h⟩ := ih (by omega)
      have a := mulCopyPrefix_result s left n (by omega)
      have b := mulCopyPrefix_result t right n (by omega)
      have fromSrc : mulSource (mulCopyPrefix s n) n = mulSource (mulCopyPrefix t n) n := by
        unfold mulSource
        rw [a.source, b.source, sp]
      have toDst : mulDest (mulCopyPrefix s n) n = mulDest (mulCopyPrefix t n) n := by
        unfold mulDest
        rw [a.dest, b.dest, dst]
      have both : decodedEvents (mulOutputCoordinate n) (mulCopyPrefix s n) =
          decodedEvents (mulOutputCoordinate n) (mulCopyPrefix t n) := by
        rw [mulOutputCoordinate_observations _ j (left.coordinate j),
          mulOutputCoordinate_observations _ j (right.coordinate j), p, h, fromSrc, toDst]
      have endA := mulOutputCoordinate_observedCursor _ j (left.coordinate j)
      have endB := mulOutputCoordinate_observedCursor _ j (right.coordinate j)
      refine ⟨?_, endA.1.trans ((congrArg (· + 24#64) p).trans endB.1.symm), endA.2.trans (h.trans endB.2.symm)⟩
      dsimp only
      rw [List.range_succ, List.flatMap_append, decodedEvents_append, decodedEvents_append,
        ← mulCopyPrefix_code s, ← mulCopyPrefix_code t]
      exact congrArg₂ List.append prefixEvents both
  have initial : instructionObservation mulCopySetup s = instructionObservation mulCopySetup t := by
    change (⟨s.pc, s.pc + 4#64, s.sp, s.sp, []⟩ : InstructionObservation) = ⟨t.pc, t.pc + 4#64, t.sp, t.sp, []⟩
    rw [pc, sp]
  unfold mulOutputCode
  rw [decodedEvents_append, decodedEvents_append]
  exact congrArg₂ List.append (congrArg (fun e => [e]) initial) (steps 4 (by decide)).1

end Crypto.Ed25519.PublicKey.ARM64
