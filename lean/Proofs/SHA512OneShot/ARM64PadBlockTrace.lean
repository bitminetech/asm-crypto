import Proofs.SHA512OneShot.ARM64PadBlock
import Proofs.SHA512OneShot.ARM64PadLoopTrace

namespace Crypto.SHA512OneShot.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses addWithCarry64_add
  runDecoded canWrite_write8)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay routineImage checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.SHA512Block.ARM64 (seedFinalProgram seedMarkerCode seedZeroPrefix zeroTestCode zeroTest_effect zeroByteCode
  paddingLoopCode paddingLoopCode_local)
open Crypto.Reference.SHA512Digest (tailCount)
open Crypto.AES128CTR.ARM64 (PublicRegisters replay_public)
open Crypto.Reference.SHA512Block (Word)

private def padMarkerEvents (pc sp ctx buffer index : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩, ⟨pc + 8#64, pc + 12#64, sp, sp, []⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, [⟨true, buffer + index, 1⟩]⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
private theorem seedMarker_observes (s : Arm64.State) (length : Word) (a : MarkerGrants s length) :
    decodedEvents seedMarkerCode s = padMarkerEvents s.pc s.sp (s.readReg64 .x19) (s.readReg64 .x21) (length &&& 127#64) := by
  obtain ⟨count, r, w⟩ := a
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at count r w
  have mask : Arm64.evalLogical .W64 .AND length 127#64 Arm64.PState.zero =
      (length &&& 127#64, none) := rfl
  simp (config := {decide := true}) [decodedEvents, padMarkerEvents, seedMarkerCode, instructionObservation,
    dataAccesses, Arm64.execInstWithSvc, Arm64.execLdr, Arm64.execStr, Arm64.execMoveWide,
    Arm64.execLogicalImm, Arm64.evalLogical, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg,
    Arm64.extendVal, Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
    Arm64.Memory.writeSized, count, r, w, mask, BitVec.add_assoc]

theorem marker_tracePublic {s t : Arm64.State} {length : Word}
    (a : MarkerGrants s length) (b : MarkerGrants t length)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (context : s.readReg64 .x19 = t.readReg64 .x19)
    (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    decodedEvents seedMarkerCode s = decodedEvents seedMarkerCode t := by
  rw [seedMarker_observes s length a, seedMarker_observes t length b, pc, sp, context, buffer]

def padTraceCode (n : Nat) := seedMarkerCode ++ paddingLoopCode (127 - n) ++ zeroTestCode

theorem padTraceCode_local (n : Nat) : (padTraceCode n).all Crypto.Poly1305.ARM64.localInstruction = true := by
  have marker : seedMarkerCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have test : zeroTestCode.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  simp [padTraceCode, paddingLoopCode_local, marker, test]

private theorem markerCursor {s : Arm64.State} (count : Word) (ready : MarkerGrants s count) :
    (mark s).readReg64 .x10 = BitVec.ofNat 64 (count.toNat % 128 + 1) := by
  rw [show (mark s).readReg64 .x10 = _ from (marker_effect s count ready).cursor, BitVec.ofNat_add]
  congr 1
  apply BitVec.eq_of_toNat_eq
  rw [tailCount, BitVec.toNat_ofNat]
  exact (Nat.mod_eq_of_lt (show count.toNat % 128 < 2^64 from
    (Nat.mod_lt _ (by decide : 0 < 128)).trans (by decide))).symm

private theorem markerGrants {s : Arm64.State} (count : Word) (ready : PadInput s count) :
    ∀ i, count.toNat % 128 + 1 ≤ i → i < 128 →
      (mark s).mem.canWrite ((mark s).readReg64 .x21 + BitVec.ofNat 64 i) 1 = true := by
  intro i lo hi
  have m := marker_effect s count ready.marker
  rw [show (mark s).mem = _ from m.memory, show (mark s).readReg64 .x21 = _ from m.buffer, canWrite_write8]
  exact ready.clear i (by omega) hi

set_option maxRecDepth 8192 in
theorem padBlock_tracePublic_at {base : Word} {s t : Arm64.State} {bytes : List (Array UInt8)}
    (marker : checkStraightLine (routineImage bytes) 40 seedMarkerCode = true)
    (test : checkStraightLine (routineImage bytes) 60 zeroTestCode = true)
    (write : checkStraightLine (routineImage bytes) 68 zeroByteCode = true) (count : Word)
    (a : PadInput s count) (b : PadInput t count) (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (routineImage bytes base).CodeLoaded s.mem) (textT : (routineImage bytes base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    let n := count.toNat % 128
    ∃ events, Replay (routineImage bytes base) s (padTraceCode n) events (padBlock s n) ∧
      Replay (routineImage bytes base) t (padTraceCode n) events (padBlock t n) := by
  let n := count.toNat % 128
  have fit : n < 128 := Nat.mod_lt _ (by decide)
  have occupied : n + 1 + (127 - n) = 128 := by omega
  have ma := marker_effect s count a.marker
  have mb := marker_effect t count b.marker
  have maPC : (mark s).pc = base + 60#64 := by
    rw [show (mark s).pc = _ from ma.pc, pcS, BitVec.add_assoc]
    rfl
  have mbPC : (mark t).pc = base + 60#64 := by
    rw [show (mark t).pc = _ from mb.pc, pcT, BitVec.add_assoc]
    rfl
  obtain ⟨front, markS⟩ := fragment_replay marker pcS textS (ma.status.trans liveS)
  obtain ⟨_, markT⟩ := fragment_replay marker pcT textT (mb.status.trans liveT)
  have sameMarker := markS.decoded_events.trans
    ((marker_tracePublic a.marker b.marker (pcS.trans pcT.symm) sp ctx buffer).trans markT.decoded_events.symm)
  have markTextS := markS.keeps_code (checkStraightLine_permitted marker) textS
  have markTextT := markT.keeps_code (checkStraightLine_permitted marker) textT
  have markSP := ma.stack.trans (sp.trans mb.stack.symm)
  obtain ⟨clear, clearS, clearT⟩ := paddingLoop_tracePublic_at test write (n + 1) maPC mbPC markTextS markTextT
    (ma.status.trans liveS) (mb.status.trans liveT) (markerCursor count a.marker) (markerCursor count b.marker)
    (markerGrants count a) (markerGrants count b) markSP (ma.buffer.trans (buffer.trans mb.buffer.symm))
    (127 - n) (by rw [occupied])
  have endS := zeroPrefix_effect (mark s) (n+1) (127-n) (markerCursor count a.marker) (markerGrants count a)
    (by rw [occupied])
  have endT := zeroPrefix_effect (mark t) (n+1) (127-n) (markerCursor count b.marker) (markerGrants count b)
    (by rw [occupied])
  have outS := padBlock_result s count a
  have outT := padBlock_result t count b
  obtain ⟨stop, testS⟩ := fragment_replay test (endS.pc.trans maPC)
    (clearS.keeps_code (paddingLoopCode_local _) markTextS) (outS.status.trans liveS)
  obtain ⟨_, testT⟩ := fragment_replay test (endT.pc.trans mbPC)
    (clearT.keeps_code (paddingLoopCode_local _) markTextT) (outT.status.trans liveT)
  have sameRegisters : PublicRegisters [10#5] (seedZeroPrefix (mark s) (127 - n)) (seedZeroPrefix (mark t) (127 - n)) := by
    refine ⟨endS.pc.trans (maPC.trans (mbPC.symm.trans endT.pc.symm)), endS.stack.trans (markSP.trans endT.stack.symm), ?_⟩
    intro r only
    simp only [List.mem_singleton] at only
    subst r
    exact endS.cursor.trans endT.cursor.symm
  have sameTest := (replay_public testS testT sameRegisters (by intro impossible; contradiction) (by decide +kernel)).1
  exact ⟨front ++ clear ++ stop, (markS.append clearS).append testS,
    (((sameMarker.symm ▸ markT).append clearT).append (sameTest.symm ▸ testT))⟩

set_option maxRecDepth 8192 in
theorem padBlock_tracePublic {base : Word} {s t : Arm64.State} (count : Word)
    (a : PadInput s count) (b : PadInput t count) (pcS : s.pc = base + 40#64) (pcT : t.pc = base + 40#64)
    (textS : (seedFinalProgram base).CodeLoaded s.mem) (textT : (seedFinalProgram base).CodeLoaded t.mem)
    (liveS : s.status = .Running) (liveT : t.status = .Running) (sp : s.sp = t.sp)
    (ctx : s.readReg64 .x19 = t.readReg64 .x19) (buffer : s.readReg64 .x21 = t.readReg64 .x21) :
    let n := count.toNat % 128
    ∃ events, Replay (seedFinalProgram base) s (padTraceCode n) events (padBlock s n) ∧
      Replay (seedFinalProgram base) t (padTraceCode n) events (padBlock t n) :=
  padBlock_tracePublic_at (by decide +kernel) (by decide +kernel) (by decide +kernel) count a b pcS pcT textS textT liveS liveT sp ctx buffer

end Crypto.SHA512OneShot.ARM64
