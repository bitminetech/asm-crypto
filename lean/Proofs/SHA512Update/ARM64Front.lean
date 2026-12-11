import Proofs.SHA512Blocks.ARM64UpdatePrelude

namespace Crypto.SHA512Update.ARM64

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.Reference.SHA512Block (Word)
open Crypto.SHA512Block.ARM64 (FinalReplay updateFrontCode updateFrontCodeAt)

abbrev code := updateFrontCodeAt 88#64
abbrev bytes := Crypto.SHA512CallerRebindImage.ARM64.update
abbrev program := Crypto.SHA512Blocks.ARM64.Caller.update

def front (s : Arm64.State) := runDecoded code s

def oldCount (s : Arm64.State) := s.mem.read64 (s.readReg64 .x0 + 64#64)
def messageCount (s : Arm64.State) := s.mem.read64 (s.readReg64 .x1 + 16#64)
def messageStart (s : Arm64.State) := s.readReg64 .x1 + s.mem.read64 (s.readReg64 .x1 + 8#64)
def fill (s : Arm64.State) := oldCount s &&& 127#64

structure FrontGrants (s : Arm64.State) : Prop where
  offsetRead : s.mem.canRead (s.readReg64 .x1 + 8#64) 8 = true
  lengthRead : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true
  countRead : s.mem.canRead (s.readReg64 .x0 + 64#64) 8 = true
  countWrite : s.mem.canWrite (s.readReg64 .x0 + 64#64) 8 = true

structure FrontResult (s out : Arm64.State) : Prop where
  memory : out.mem = s.mem.write64 (s.readReg64 .x0 + 64#64) (oldCount s + messageCount s)
  source : out.readReg64 .x20 = messageStart s
  remaining : out.readReg64 .x21 = messageCount s
  filled : out.readReg64 .x22 = fill s
  context : out.readReg64 .x19 = s.readReg64 .x0
  stack : out.sp = s.sp
  cursor : out.pc = s.pc + if fill s = 0#64 then 120#64 else 36#64
  status : out.status = s.status

theorem front_checked : checkStraightLine program 28 code = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem front_effect (s : Arm64.State) (grants : FrontGrants s) : FrontResult s (front s) := by
  obtain ⟨off, len, count, write⟩ := grants
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at off len count write
  constructor <;>
    simp (config := {decide := true}) [front, code, oldCount, messageCount, messageStart, fill,
      updateFrontCodeAt, updateFrontCode, runDecoded, Arm64.execInstWithSvc,
      Arm64.execLogicalShift, Arm64.execLogicalImm, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
      Arm64.Memory.readSized, Arm64.Memory.writeSized, addWithCarry64_add,
      off, len, count, write, BitVec.add_assoc]
  all_goals split <;> rfl

theorem front_replay {base : Word} (s : Arm64.State) (grants : FrontGrants s)
    (entry : s.pc = base + 28#64) (image : (program base).CodeLoaded s.mem)
    (alive : s.status = .Running) : FinalReplay bytes base s (front s) :=
  FinalReplay.fragment front_checked entry image ((front_effect s grants).status.trans alive)


open Crypto.ARM64.Imported (InstructionObservation instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (Replay fragment_replay)

def frontEvents (pc sp ctx desc count : Word) : List InstructionObservation :=
  [⟨pc, pc + 4#64, sp, sp, []⟩,
    ⟨pc + 4#64, pc + 8#64, sp, sp, [⟨false, desc + 8#64, 8⟩]⟩,
    ⟨pc + 8#64, pc + 12#64, sp, sp, [⟨false, desc + 16#64, 8⟩]⟩,
    ⟨pc + 12#64, pc + 16#64, sp, sp, []⟩,
    ⟨pc + 16#64, pc + 20#64, sp, sp, [⟨false, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 20#64, pc + 24#64, sp, sp, []⟩,
    ⟨pc + 24#64, pc + 28#64, sp, sp, []⟩,
    ⟨pc + 28#64, pc + 32#64, sp, sp, [⟨true, ctx + 64#64, 8⟩]⟩,
    ⟨pc + 32#64, pc + (if count = 0#64 then 120#64 else 36#64), sp, sp, []⟩]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem front_observed (s : Arm64.State) (ready : FrontGrants s) :
    decodedEvents code s = frontEvents s.pc s.sp (s.readReg64 .x0) (s.readReg64 .x1) (fill s) := by
  obtain ⟨off, len, count, write⟩ := ready
  simp (config := {decide := true}) only [Arm64.State.readReg64, Arm64.RegFile.read, ↓reduceIte] at off len count write
  by_cases empty : s.mem.read64 (s.regs.regs 0#5 + 64#64) &&& 127#64 = 0#64 <;>
    simp (config := {decide := true}) [decodedEvents, frontEvents, instructionObservation, dataAccesses, code,
      fill, oldCount, updateFrontCodeAt, updateFrontCode, Arm64.execInstWithSvc, Arm64.execLogicalShift,
      Arm64.execLogicalImm, Arm64.shiftVal, Arm64.shift64, Arm64.evalLogical,
      Arm64.execAddSubShift, Arm64.evalAddSub, Arm64.execLdr, Arm64.execStr, Arm64.evalAddrMode,
      Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned, Arm64.AddrMode.baseReg, Arm64.State.readReg,
      Arm64.State.readReg64, Arm64.State.writeReg, Arm64.State.writeReg64, Arm64.State.advancePC,
      Arm64.State.setPC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write, Arm64.Memory.readSized,
      Arm64.Memory.writeSized, addWithCarry64_add, off, len, count, write, empty, BitVec.add_assoc]

theorem front_matched {base s t} (a : FrontGrants s) (b : FrontGrants t)
    (pcS : s.pc = base + 28#64) (pcT : t.pc = base + 28#64)
    (liveS : s.status = .Running) (liveT : t.status = .Running)
    (textS : (program base).CodeLoaded s.mem) (textT : (program base).CodeLoaded t.mem)
    (stack : s.sp = t.sp) (ctx : s.readReg64 .x0 = t.readReg64 .x0) (desc : s.readReg64 .x1 = t.readReg64 .x1)
    (sameFill : fill s = fill t) :
    ∃ events, Replay (program base) s code events (front s) ∧ Replay (program base) t code events (front t) := by
  obtain ⟨_, one⟩ := fragment_replay front_checked pcS textS ((front_effect s a).status.trans liveS)
  obtain ⟨_, two⟩ := fragment_replay front_checked pcT textT ((front_effect t b).status.trans liveT)
  have obs : decodedEvents code s = decodedEvents code t := by
    rw [front_observed s a, front_observed t b, pcS, pcT, stack, ctx, desc, sameFill]
  have same := one.decoded_events.trans (obs.trans two.decoded_events.symm)
  exact ⟨_, one, same.symm ▸ two⟩

end Crypto.SHA512Update.ARM64
