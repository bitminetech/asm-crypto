import Proofs.SHA512Block.ARM64CompressionTrace
import Proofs.SHA512Block.ARM64OneBlockReplay

namespace Crypto.SHA512Block.ARM64

open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses runDecoded
  addWithCarry64_add addWithCarry64_sub)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay run_append)
open Crypto.AES128CTR.ARM64 (decoded_register_frame nativeSaved)
open Crypto.Reference.SHA512Block (Word)

private def blockBeginEvents (pc sp : Word) : List InstructionObservation :=
  let reserved := sp - 640#64
  [⟨pc, pc + 4#64, sp, reserved, []⟩, ⟨pc + 4#64, pc + 8#64, reserved, reserved, []⟩,
    ⟨pc + 8#64, pc + 12#64, reserved, reserved, []⟩, ⟨pc + 12#64, pc + 16#64, reserved, reserved, []⟩]

private def blockEndEvents (pc sp lr : Word) : List InstructionObservation :=
  let root := sp + 640#64
  [⟨pc, pc + 4#64, sp, sp, []⟩, ⟨pc + 4#64, pc + 8#64, sp, sp, []⟩,
    ⟨pc + 8#64, pc + 12#64, sp, root, []⟩, ⟨pc + 12#64, lr, root, root, []⟩]

private theorem blockEntry_observed (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    decodedEvents blockEntry s = blockBeginEvents s.pc s.sp := by
  have count : s.regs.regs 2#5 = 1#64 := one
  simp (config := {decide := true}) [decodedEvents, blockEntry, blockBeginEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.execMoveWide, Arm64.evalAddSub,
    addWithCarry64_add, Arm64.State.readReg, Arm64.State.readReg64,
    Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC, Arm64.RegFile.read, Arm64.RegFile.write,
    count, BitVec.add_assoc]
  exact addWithCarry64_sub s.sp 640#64

private theorem blockReturn_observed (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    decodedEvents blockReturn s = blockEndEvents s.pc s.sp (s.readReg64 .lr) := by
  have count : s.regs.regs 2#5 = 1#64 := one
  simp (config := {decide := true}) [decodedEvents, blockReturn, blockEndEvents, instructionObservation, dataAccesses,
    Arm64.execInstWithSvc, Arm64.execAddSubImm, Arm64.evalAddSub, addWithCarry64_add,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.advancePC, Arm64.State.setPC, Arm64.State.setPState, Arm64.RegFile.read, Arm64.RegFile.write,
    count, BitVec.add_assoc, Arm64.ConditionHolds]

private theorem blockEntry_native {base s} (one : s.readReg64 .x2 = 1#64)
    (pc : s.pc = base) (text : (blockProgram base).CodeLoaded s.mem) (alive : s.status = .Running) :
    Replay (blockProgram base) s blockEntry (blockBeginEvents s.pc s.sp) (oneBlockEntry s) := by
  have frontCheck : checkStraightLine blockProgram 0 (blockEntry.take 2) = true := by decide +kernel
  have restCheck : checkStraightLine blockProgram 8 (blockEntry.drop 2) = true := by decide +kernel
  have gate := oneBlockGate_effect s one
  have entry := oneBlockEntry_effect s one
  let mid := runDecoded (blockEntry.take 2) s
  have midPC : mid.pc = base + BitVec.ofNat 64 8 := gate.1.trans (congrArg (· + 8#64) pc)
  have endLive : (runDecoded (blockEntry.drop 2) mid).status = .Running := by
    unfold mid
    rw [← run_append, List.take_append_drop]
    exact entry.status.trans alive
  obtain ⟨_, a⟩ := fragment_replay frontCheck (by simpa using pc) text (gate.2.trans alive)
  obtain ⟨_, b⟩ := fragment_replay restCheck midPC (a.keeps_code (checkStraightLine_permitted frontCheck) text) endLive
  have first := a.append b
  rw [← run_append, List.take_append_drop] at first
  rw [first.decoded_events, blockEntry_observed s one] at first
  exact first

private theorem leavePC (s : Arm64.State) (one : s.readReg64 .x2 = 1#64) :
    let mid := runDecoded (blockReturn.take 2) s
    mid.pc = s.pc + 8#64 ∧ mid.status = s.status := by
  have count : s.regs.regs 2#5 = 1#64 := one
  simp (config := {decide := true}) [blockReturn, runDecoded, Arm64.execInstWithSvc, Arm64.execAddSubImm,
    Arm64.evalAddSub, Arm64.State.readReg, Arm64.State.readReg64, Arm64.RegFile.read, Arm64.State.writeReg,
    Arm64.State.advancePC, Arm64.State.setPState, count, BitVec.add_assoc]

private theorem blockReturn_native {base s} (one : s.readReg64 .x2 = 1#64)
    (pc : s.pc = base + 908#64) (text : (blockProgram base).CodeLoaded s.mem) (alive : s.status = .Running) :
    Replay (blockProgram base) s blockReturn (blockEndEvents s.pc s.sp (s.readReg64 .lr)) (runDecoded blockReturn s) := by
  have frontCheck : checkStraightLine blockProgram 908 (blockReturn.take 2) = true := by decide +kernel
  have restCheck : checkStraightLine blockProgram 916 (blockReturn.drop 2) = true := by decide +kernel
  let mid := runDecoded (blockReturn.take 2) s
  have gate := leavePC s one
  have site : mid.pc = base + BitVec.ofNat 64 916 := by
    rw [show mid.pc = _ from gate.1, pc, BitVec.add_assoc]
    rfl
  have last : (runDecoded (blockReturn.drop 2) mid).status = .Running := by
    unfold mid
    rw [← run_append, List.take_append_drop]
    exact (oneBlockExit_effect s one).status.trans alive
  obtain ⟨_, a⟩ := fragment_replay frontCheck pc text (gate.2.trans alive)
  obtain ⟨_, b⟩ := fragment_replay restCheck site (a.keeps_code (checkStraightLine_permitted frontCheck) text) last
  have p := a.append b
  rw [← run_append, List.take_append_drop] at p
  rw [p.decoded_events, blockReturn_observed s one] at p
  exact p

private theorem compressorBody_local : compressorTraceCode.all Crypto.Poly1305.ARM64.localInstruction = true := by
  have count : scheduleCount.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have prepare : roundSetup.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  simp [compressorTraceCode, loadInputCode_local, scheduleLoopCode_local, allRoundGroupsCode_good,
    feedCode_local 4 (by decide), count, prepare]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem oneBlock_tracePublic {base : Word} {s t : Arm64.State} (a : OneBlockInput s) (b : OneBlockInput t)
    (pcA : s.pc = base) (pcB : t.pc = base)
    (textA : (blockProgram base).CodeLoaded s.mem) (textB : (blockProgram base).CodeLoaded t.mem)
    (liveA : s.status = .Running) (liveB : t.status = .Running)
    (sp : s.sp = t.sp) (src : s.readReg64 .x1 = t.readReg64 .x1)
    (hash : hashAddress s = hashAddress t) (lr : s.readReg64 .lr = t.readReg64 .lr) :
    ∃ e, Replay (blockProgram base) s (blockEntry ++ compressorTraceCode ++ blockReturn) e (oneBlockReturn s) ∧
      Replay (blockProgram base) t (blockEntry ++ compressorTraceCode ++ blockReturn) e (oneBlockReturn t) := by
  have enterA := oneBlockEntry_effect s a.one
  have enterB := oneBlockEntry_effect t b.one
  have begin := blockEntry_native a.one pcA textA liveA
  have start := blockEntry_native b.one pcB textB liveB
  have sameEntry : blockBeginEvents s.pc s.sp = blockBeginEvents t.pc t.sp := by rw [pcA, pcB, sp]
  have allowed : blockEntry.all Crypto.Poly1305.ARM64.localInstruction = true := by decide +kernel
  have preA := enterA.pc.trans (congrArg (· + 16#64) pcA)
  have preB := enterB.pc.trans (congrArg (· + 16#64) pcB)
  obtain ⟨mid, bodyA, bodyB⟩ := compressor_tracePublic a.prepared b.prepared preA preB
    (begin.keeps_code allowed textA) (start.keeps_code allowed textB)
    (enterA.status.trans liveA) (enterB.status.trans liveB)
    (enterA.stack.trans ((congrArg (· - 640#64) sp).trans enterB.stack.symm))
    (enterA.source.trans (src.trans enterB.source.symm)) (enterA.hash.trans (hash.trans enterB.hash.symm))
  let u := compressorDigest (oneBlockEntry s)
  let v := compressorDigest (oneBlockEntry t)
  have outA := compressorDigest_control (oneBlockEntry s) a.prepared
  have outB := compressorDigest_control (oneBlockEntry t) b.prepared
  have postA : u.pc = base + 908#64 := by
    rw [show u.pc = _ from outA.pc, preA, BitVec.add_assoc]
    rfl
  have postB : v.pc = base + 908#64 := by
    rw [show v.pc = _ from outB.pc, preB, BitVec.add_assoc]
    rfl
  have link (seed : Arm64.State) :
      (compressorDigest (oneBlockEntry seed)).readReg64 .lr = seed.readReg64 .lr :=
    ((compressor_keeps (oneBlockEntry seed)).regs 30 (by decide)).trans
      ((decoded_register_frame nativeSaved blockEntry seed (by decide +kernel)).regs 30 (by decide))
  have restoreA := blockReturn_native (outA.blocks.trans enterA.count) postA
    (bodyA.keeps_code compressorBody_local (begin.keeps_code allowed textA)) bodyA.done_running
  have restoreB := blockReturn_native (outB.blocks.trans enterB.count) postB
    (bodyB.keeps_code compressorBody_local (start.keeps_code allowed textB)) bodyB.done_running
  have sharedSP : u.sp = v.sp := outA.stack.trans (enterA.stack.trans ((congrArg (· - 640#64) sp).trans
      (enterB.stack.symm.trans outB.stack.symm)))
  have sharedLR : u.readReg64 .lr = v.readReg64 .lr := (link s).trans (lr.trans (link t).symm)
  have endSame : blockEndEvents u.pc u.sp (u.readReg64 .lr) = blockEndEvents v.pc v.sp (v.readReg64 .lr) := by
    rw [postA, postB, sharedSP, sharedLR]
  exact ⟨_, (begin.append bodyA).append restoreA, ((sameEntry.symm ▸ start).append bodyB).append (endSame.symm ▸ restoreB)⟩

end Crypto.SHA512Block.ARM64
