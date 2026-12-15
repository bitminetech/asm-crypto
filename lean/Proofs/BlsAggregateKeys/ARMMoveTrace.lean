import Proofs.BlsAggregateKeys.ARMMove

namespace Crypto.BlsAggregateKeys.ARM64
open Arm64
open Crypto.ARM64.Imported (InstructionObservation runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append writeWords_canRead writeWords_canWrite)
open Crypto.BlsFp12Conjugate (copyWords)
set_option maxRecDepth 18000
set_option maxHeartbeats 4200000

def pairEvents (pc sp src dst : Address) : List InstructionObservation :=
  [⟨pc,pc+4#64,sp,sp,[⟨false,src,8⟩,⟨false,src+8#64,8⟩]⟩,
   ⟨pc+4#64,pc+8#64,sp,sp,[⟨true,dst,8⟩,⟨true,dst+8#64,8⟩]⟩]

theorem pair_events (s : Arm64.State)
    (readLow : s.mem.canRead (pairSource s) 8 = true)
    (readHigh : s.mem.canRead (pairSource s + 8#64) 8 = true)
    (writeLow : s.mem.canWrite (pairTarget s) 8 = true)
    (writeHigh : s.mem.canWrite (pairTarget s + 8#64) 8 = true) :
    decodedEvents copyPair s = pairEvents s.pc s.sp (pairSource s) (pairTarget s) := by
  simp (config := {decide := true}) [pairSource, pairTarget, Arm64.Reg.x9, Arm64.Reg.x10, Arm64.State.readReg64, Arm64.RegFile.read] at readLow readHigh writeLow writeHigh
  simp (config := {decide := true}) [copyPair,pairEvents,decodedEvents,instructionObservation,dataAccesses,MemWidth.bytes, pairSource, pairTarget, runDecoded, Arm64.execInstWithSvc,
    Arm64.execStp, Arm64.execLdp, Arm64.evalAddrMode, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.State.writeReg, Arm64.State.writeReg64,
    Arm64.State.readReg, Arm64.State.readReg64, Arm64.State.advancePC, Arm64.State.setMem, Arm64.RegFile.read, Arm64.RegFile.write,
    Arm64.Memory.readSized, Arm64.Memory.writeSized, Arm64.Reg.x9, Arm64.Reg.x10,
    Arm64.Reg.x9, Arm64.Reg.x10, Arm64.Reg.x19, Arm64.Reg.x20, BitVec.add_assoc,
    readLow, readHigh, writeLow, writeHigh]


theorem back_event (s : State) (d : Address) :
    decodedEvents [.bCond .NE d] s =
      [⟨s.pc,s.pc + (if s.pstate.z then 4#64 else d),s.sp,s.sp,[]⟩] := by
  cases h : s.pstate.z <;> simp [decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,
    ConditionHolds,h,State.advancePC,State.setPC]

def repeatEvents (pc sp src dst count : Address) :=
  pairEvents pc sp src dst ++
    [⟨pc+8#64,pc+8#64+4#64,sp,sp,[]⟩,
     ⟨pc+8#64+4#64,pc+8#64+4#64+(if count-1#64 == 0#64 then 4#64 else -12#64),sp,sp,[]⟩]

theorem lower_events (s : State) : decodedEvents [subOne] s = [⟨s.pc,s.pc+4#64,s.sp,s.sp,[]⟩] := by
  simp [subOne,decodedEvents,instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,
    evalAddSub,State.writeReg,State.writeReg64,State.advancePC,State.setPState]

theorem Copying.events {s : State} (proof : Copying s) (n : Nat) (fit : n < 9) :
    let mid := copied s n
    decodedEvents repeatPair mid =
      repeatEvents mid.pc mid.sp (pairSource mid) (pairTarget mid) (mid.readReg64 .x11) := by
    let mid := copied s n
    have old := proof.proved n (by omega)
    have lo : 8 * (2 * n) = 16 * n := by omega
    have hi : 8 * (2 * n + 1) = 16 * n + 8 := by omega
    have fitLow : 2 * n < 2 * 9 := by omega
    have fitHigh : 2 * n + 1 < 2 * 9 := by omega
    have rl : mid.mem.canRead (pairSource mid) 8 = true := by
      rw [old.memory, old.source, ← lo]
      exact writeWords_canRead _ _ _ _ _ _ (proof.read ⟨2 * n, fitLow⟩)
    have rh : mid.mem.canRead (pairSource mid + 8#64) 8 = true := by
      rw [old.memory, old.source, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi]
      exact writeWords_canRead _ _ _ _ _ _ (proof.read ⟨2 * n + 1, fitHigh⟩)
    have wl : mid.mem.canWrite (pairTarget mid) 8 = true := by
      rw [old.memory, old.target, ← lo, copyWords, writeWords_canWrite]
      exact proof.write ⟨2 * n, fitLow⟩
    have wh : mid.mem.canWrite (pairTarget mid + 8#64) 8 = true := by
      rw [old.memory, old.target, BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl,
        ← BitVec.ofNat_add, ← hi, copyWords, writeWords_canWrite]
      exact proof.write ⟨2 * n + 1, fitHigh⟩
    obtain ⟨_,_,_,pc,_,sp,_,_,_,i⟩ := copy_pair mid rl rh wl wh
    obtain ⟨_,_,_,pc2,sp2,_,_,_,_,_,flag⟩ := lower_count (runDecoded copyPair mid)
    have shape : repeatPair = copyPair ++ ([subOne] ++ [.bCond .NE (-12#64)]) := rfl
    dsimp only
    rw [shape,decodedEvents_append,decodedEvents_append,pair_events _ rl rh wl wh,
      lower_events,back_event,pc2,sp2,flag,pc,sp,i]
    rfl

theorem transfer_public (s t : State) (a : Copying s) (b : Copying t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) (src : pairSource s = pairSource t)
    (dst : pairTarget s = pairTarget t) (n : Nat) (bound : n ≤ 9) :
    transferTrace s n = transferTrace t n ∧ (transferTrace s n).length = 4*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    obtain ⟨eq,len⟩ := ih (by omega)
    have x := a.proved n (by omega)
    have y := b.proved n (by omega)
    rw [transferTrace,transferTrace,a.events n bound,b.events n bound,x.pc,y.pc,x.stack,y.stack,
      x.source,y.source,x.target,y.target,x.pairs,y.pairs,pc,sp,src,dst,List.length_append,len]
    rw [eq]
    exact ⟨rfl,by simp [repeatEvents,pairEvents,Nat.mul_succ]⟩

theorem move_public (s t : State) (a : Copying (moving s)) (b : Copying (moving t))
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    moveTrace s = moveTrace t ∧ (moveTrace s).length = 39 := by
  obtain ⟨xs,xd,_,xp,xsp,_⟩ := vector_start s
  obtain ⟨ys,yd,_,yp,ysp,_⟩ := vector_start t
  have start : decodedEvents copyStart s = decodedEvents copyStart t := by
    simp [copyStart,decodedEvents,instructionObservation,dataAccesses,Crypto.Poly1305.ARM64.addImm,
      execInstWithSvc,execAddSubImm,evalAddSub,State.writeReg,State.writeReg64,State.advancePC,
      execMoveWide,pc,sp]
  obtain ⟨eq,len⟩ := transfer_public _ _ a b (by rw [moving,moving,xp,yp,pc])
    (by rw [moving,moving,xsp,ysp,sp]) (by rw [moving,moving,xs,ys,sp]) (by rw [moving,moving,xd,yd,sp]) 9 le_rfl
  unfold moveTrace
  rw [List.length_append,len,eq,start]
  exact ⟨rfl,rfl⟩

end Crypto.BlsAggregateKeys.ARM64
