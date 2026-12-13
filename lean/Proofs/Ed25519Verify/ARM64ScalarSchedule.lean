import Proofs.Ed25519Verify.ARM64KeyReturn
import Proofs.Ed25519Verify.ARM64LinearReplay

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.Ed25519.FePow.ARM64 (fieldAt)
open Crypto.Ed25519.Sign.ARM64 (Schedule)
open Crypto.Poly1305.ARM64 (NativeABIFields)
open Crypto.ChaCha20.ARM64 (execute)
open EthLib.Base.ByteOrder (ofLE)
open private ldp from Proofs.Ed25519Verify.ARM64ScalarGate
open private decodedPlatform from Proofs.Ed25519Sign.ARM64SavedArgs

private def orderPair (p : BitVec 64) : List DataAccess := [⟨false, p, 8⟩, ⟨false, p + 8#64, 8⟩]

private def linearEvent (pc sp : BitVec 64) (i : Nat) (observed : List DataAccess := []) : InstructionObservation :=
  ⟨pc + BitVec.ofNat 64 (4 * i), pc + BitVec.ofNat 64 (4 * i + 4), sp, sp, observed⟩

def scalarTrace (pc sp sig : BitVec 64) (small : Bool) : List InstructionObservation :=
  [linearEvent pc sp 0 (orderPair (sig + 32#64)), linearEvent pc sp 1 (orderPair (sig + 48#64)),
   linearEvent pc sp 2, linearEvent pc sp 3 (orderPair (pc + 0x15a0#64)),
   linearEvent pc sp 4 (orderPair (pc + 0x15b0#64)), linearEvent pc sp 5,
   linearEvent pc sp 6, linearEvent pc sp 7, linearEvent pc sp 8,
   ⟨pc + 36#64, pc + (if small then 40#64 else 304#64), sp, sp, []⟩]

private def EntryRegs (s out : State) : Prop :=
  out.readReg64 .x19 = s.readReg64 .x19 ∧ out.readReg64 .x20 = s.readReg64 .x20 ∧
  out.readReg64 .x21 = s.readReg64 .x21 ∧ out.readReg64 .x22 = s.readReg64 .x22

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem orderLoad_effect (s : State) (grants : ScalarReads s) :
    EntryRegs s (runDecoded orderLoad s) ∧
    decodedEvents orderLoad s =
      [linearEvent s.pc s.sp 0 (orderPair (s.readReg64 .x21 + 32#64)),
       linearEvent s.pc s.sp 1 (orderPair (s.readReg64 .x21 + 48#64)), linearEvent s.pc s.sp 2,
       linearEvent s.pc s.sp 3 (orderPair (s.pc + 0x15a0#64)),
       linearEvent s.pc s.sp 4 (orderPair (s.pc + 0x15b0#64))] := by
  have a := grants.signature 0
  have b := grants.signature 1
  have c := grants.signature 2
  have d := grants.signature 3
  have e := grants.order 0
  have f := grants.order 1
  have g := grants.order 2
  have h := grants.order 3
  change s.mem.canRead (s.readReg64 .x21 + 32#64) 8 = true at a
  change s.mem.canRead (s.readReg64 .x21 + 40#64) 8 = true at b
  change s.mem.canRead (s.readReg64 .x21 + 48#64) 8 = true at c
  change s.mem.canRead (s.readReg64 .x21 + 56#64) 8 = true at d
  change s.mem.canRead (s.pc + 0x15a0#64 + 0#64) 8 = true at e
  change s.mem.canRead (s.pc + 0x15a0#64 + 8#64) 8 = true at f
  change s.mem.canRead (s.pc + 0x15a0#64 + 16#64) 8 = true at g
  change s.mem.canRead (s.pc + 0x15a0#64 + 24#64) 8 = true at h
  simp only [BitVec.add_zero, BitVec.add_assoc] at e f g h
  change s.mem.canRead (s.pc + 5536#64) 8 = true at e
  change s.mem.canRead (s.pc + 5544#64) 8 = true at f
  change s.mem.canRead (s.pc + 5552#64) 8 = true at g
  change s.mem.canRead (s.pc + 5560#64) 8 = true at h
  simp (config := {decide := true}) only [State.readReg64, State.readReg, RegFile.read, Bool.false_eq_true, if_false] at a b c d
  simp (config := {decide := true}) [orderLoad, ldp, EntryRegs, linearEvent, orderPair,
    decodedEvents, instructionObservation, dataAccesses,
    runDecoded, execInstWithSvc, execLdp, checkAddrSPAligned, checkRegSPAligned, AddrMode.baseReg, evalAddrMode,
    MemWidth.bytes, Memory.readSized, State.readReg, State.writeReg, State.readReg64, State.writeReg64,
    State.advancePC, State.setPC, RegFile.read, RegFile.write, BitVec.add_assoc, a, b, c, d, e, f, g, h]

set_option maxRecDepth 7000 in
set_option maxHeartbeats 2500000 in
private theorem orderCheck_effect (s : State) : EntryRegs s (runDecoded orderCheck s) ∧
    decodedEvents orderCheck s = [linearEvent s.pc s.sp 0, linearEvent s.pc s.sp 1,
      linearEvent s.pc s.sp 2, linearEvent s.pc s.sp 3] := by
  constructor
  · simp only [EntryRegs, orderCheck, runDecoded, execInstWithSvc, execAddSubShift, execAddSubCarry,
      evalAddSub, State.writeReg, State.writeReg64, State.advancePC, State.setPC, State.setPState]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · simp only [orderCheck, decodedEvents, instructionObservation, dataAccesses, linearEvent, execInstWithSvc,
      execAddSubShift, execAddSubCarry, evalAddSub, State.writeReg, State.writeReg64, State.advancePC,
      State.setPC, State.setPState, if_true, BitVec.add_assoc, show BitVec.ofNat 64 (4 * 0) = 0#64 from rfl,
      BitVec.add_zero]
    rfl

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3500000 in
theorem scalarGate_observation (s : State) (reads : ScalarReads s)
    (literal : ofLE (fieldAt s (orderAddress s)) = ScalarAdd.order) :
    decodedEvents (orderLoad ++ orderCheck ++ [orderJump]) s =
      scalarTrace s.pc s.sp (s.readReg64 .x21)
        (decide (ofLE (fieldAt s (s.readReg64 .x21 + 32#64)) < ScalarAdd.order)) ∧
    EntryRegs s (scalarGate s) ∧ NativeABIFields s (scalarGate s) := by
  let a := runDecoded orderLoad s
  let b := runDecoded orderCheck a
  obtain ⟨areg, atrace⟩ := orderLoad_effect s reads
  obtain ⟨breg, btrace⟩ := orderCheck_effect a
  obtain ⟨_, _, apc, _, asp, _⟩ := loadedOrder s reads
  obtain ⟨_, bpc, _, bsp, _⟩ := checkedOrder a
  obtain ⟨outPC, _, outSP, _⟩ := scalarGate_effect s reads literal
  change a.pc = s.pc + 20#64 at apc
  change a.sp = s.sp at asp
  change b.pc = a.pc + 16#64 at bpc
  change b.sp = a.sp at bsp
  have last : instructionObservation orderJump b =
      ⟨s.pc + 36#64, (scalarGate s).pc, s.sp, s.sp, []⟩ := by
    change (⟨b.pc, (scalarGate s).pc, b.sp, (scalarGate s).sp, []⟩ : InstructionObservation) = _
    rw [bpc, apc, bsp, asp, outSP, BitVec.add_assoc]
    rfl
  refine ⟨?_, ?_, ?_⟩
  · have splitTrace (s : State) (first second : List Instr) (last : Instr) :
        decodedEvents (first ++ second ++ [last]) s = decodedEvents first s ++
          (decodedEvents second (runDecoded first s) ++
            [instructionObservation last (runDecoded second (runDecoded first s))]) := by
      rw [List.append_assoc, decodedEvents_append, decodedEvents_append]
      rfl
    rw [splitTrace, atrace]
    rw [show runDecoded orderLoad s = a from rfl, btrace,
      show runDecoded orderCheck a = b from rfl, last, apc, asp, outPC]
    simp only [scalarTrace, linearEvent, BitVec.add_assoc, decide_eq_true_eq]
    rfl
  · have jumpRegs (state : State) : EntryRegs state (execute orderJump state) := by
      change EntryRegs state (if state.pstate.c then state.setPC (state.pc + 268#64) else state.advancePC)
      split <;> exact ⟨rfl, rfl, rfl, rfl⟩
    have creg : EntryRegs b (scalarGate s) := jumpRegs b
    exact ⟨creg.1.trans (breg.1.trans areg.1), creg.2.1.trans (breg.2.1.trans areg.2.1),
      creg.2.2.1.trans (breg.2.2.1.trans areg.2.2.1), creg.2.2.2.trans (breg.2.2.2.trans areg.2.2.2)⟩
  · have aPlatform : NativeABIFields s a := decodedPlatform orderLoad s (by decide +kernel)
    have bPlatform : NativeABIFields a b := decodedPlatform orderCheck a (by decide +kernel)
    have cPlatform : NativeABIFields b (scalarGate s) := decodedPlatform [orderJump] b (by decide +kernel)
    exact Crypto.Ed25519.PointEncode.ARM64.platformCompose aPlatform
      (Crypto.Ed25519.PointEncode.ARM64.platformCompose bPlatform cPlatform)

end Crypto.Ed25519.Verify.ARM64
