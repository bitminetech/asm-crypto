import Proofs.BlsG1InSubgroup.ARMLinked

set_option maxRecDepth 16000
set_option maxHeartbeats 9000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State Instr)
open Crypto.Baseline
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open Crypto.BlsG1Add.ARM64 (logic boolWord)

def resultTail : List Instr :=
  [logic .AND .x9 .x9 .x22,logic .ORR .x9 .x9 .x21,
   .str .X64 .x9 (.Offset .x20 0),Crypto.X25519.Mul.ARM64.movz .x0 0]

private def resultBits : List Instr := resultTail.take 2
private def emitResult : Instr := .str .X64 .x9 (.Offset .x20 0)

private theorem bit_effect (s : State) :
    let t := runDecoded resultBits s
    t.readReg64 .x9 = (s.readReg64 .x9 &&& s.readReg64 .x22) ||| s.readReg64 .x21 ∧
    t.pc = s.pc+8#64 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧ t.status = s.status ∧
    t.readReg64 .x20 = s.readReg64 .x20 := by
  simp (config := {decide := true}) [resultBits,resultTail,logic,runDecoded,Arm64.execInstWithSvc,
    Arm64.execLogicalShift,Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,State.readReg,
    State.readReg64,State.writeReg,State.writeReg64,State.advancePC,Arm64.RegFile.read,Arm64.RegFile.write,
    BitVec.add_assoc]

private theorem store_word (s : State) (write : s.mem.canWrite (s.readReg64 .x20) 8 = true) :
    runDecoded [emitResult] s =
      (s.setMem (s.mem.write64 (s.readReg64 .x20) (s.readReg64 .x9))).advancePC := by
  have granted := write
  simp (config := {decide := true}) [State.readReg64,State.readReg,Arm64.Reg.x20,Arm64.RegFile.read] at granted
  simp [emitResult,runDecoded,Arm64.execInstWithSvc,Arm64.execStr,Arm64.checkAddrSPAligned,
    Arm64.checkRegSPAligned,Arm64.AddrMode.baseReg,Arm64.evalAddrMode,Arm64.Memory.writeSized,
    State.readReg,State.readReg64,Arm64.Reg.x20,Arm64.Reg.x9,Arm64.RegFile.read,granted]

theorem bool_and (a b : Bool) : boolWord a &&& boolWord b = boolWord (a && b) := by
  cases a <;> cases b <;> decide +kernel

theorem bool_or (a b : Bool) : boolWord a ||| boolWord b = boolWord (a || b) := by
  cases a <;> cases b <;> decide +kernel

structure StoredBit (base : Word) (s t : State) (bit : Bool) : Prop where
  pc : t.pc = base+500#64
  memory : t.mem = s.mem.write64 (s.readReg64 .x20) (boolWord bit)
  stack : t.sp = s.sp
  status : t.readReg64 .x0 = 0#64
  live : t.status = .Running

theorem store_membership {base : Word} {s : State} {pInf equalsX zeroY : Bool}
    (site : s.pc = base+484#64) (loaded : (wrapperImageAt base (.wrapper)).CodeLoaded s.mem)
    (live : s.status = .Running) (write : s.mem.canWrite (s.readReg64 .x20) 8 = true)
    (infinite : s.readReg64 .x21 = boolWord pInf) (x : s.readReg64 .x22 = boolWord equalsX)
    (y : s.readReg64 .x9 = boolWord zeroY) :
    ∃ t events, LinkedExecution (wrapperImageAt base) s events t ∧
      StoredBit base s t (pInf || (equalsX && zeroY)) ∧
      Crypto.Poly1305.ARM64.Replay (wrapperImageAt base (.wrapper)) s resultTail events t := by
  let flags := runDecoded resultBits s
  obtain ⟨arithmetic,flagsPC,flagsMem,flagsSP,flagsLive,flagsOut⟩ := bit_effect s
  have ready : flags.mem.canWrite (flags.readReg64 .x20) 8 = true := by rw [flagsMem,flagsOut]; exact write
  have written := store_word flags ready
  let stored := (flags.setMem (flags.mem.write64 (flags.readReg64 .x20) (flags.readReg64 .x9))).advancePC
  let t := runDecoded resultTail s
  have state : t = runDecoded [Crypto.X25519.Mul.ARM64.movz .x0 0] stored := by
    change runDecoded (resultBits ++ [emitResult] ++ [Crypto.X25519.Mul.ARM64.movz .x0 0]) s = _
    rw [Crypto.Poly1305.ARM64.run_append,Crypto.Poly1305.ARM64.run_append]
    change runDecoded [Crypto.X25519.Mul.ARM64.movz .x0 0] (runDecoded [emitResult] flags) = _
    rw [written]
  have done : t.status = .Running := by rw [state]; exact flagsLive.trans live
  have decoded : checkStraightLine wrapperProgram 484 resultTail = true := by decide +kernel
  obtain ⟨events,path⟩ := fragment_replay decoded site loaded done
  refine ⟨t,events,replay_linked (imageAt := wrapperImageAt base) (routine := .wrapper) path
    (checkStraightLine_permitted decoded),⟨?_,?_,?_,?_,done⟩,path⟩
  · rw [state]
    change flags.pc+4#64+4#64 = _
    rw [flagsPC,site,BitVec.add_assoc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  · rw [state]
    change flags.mem.write64 (flags.readReg64 .x20) (flags.readReg64 .x9) = _
    rw [flagsMem,flagsOut,arithmetic,y,x,infinite,bool_and,bool_or,Bool.and_comm zeroY,Bool.or_comm _ pInf]
  · rw [state]; exact flagsSP
  · rw [state]
    simp (config := {decide := true}) [Crypto.X25519.Mul.ARM64.movz,runDecoded,
      Arm64.execInstWithSvc,Arm64.execMoveWide,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
      Arm64.RegFile.read,Arm64.RegFile.write]

end Crypto.BlsG1InSubgroup.ARM64
