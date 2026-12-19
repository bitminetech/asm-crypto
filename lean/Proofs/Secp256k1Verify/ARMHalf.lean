import Proofs.Secp256k1Verify.ARMSaved

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd (Word subWord)
open Crypto.P256.ModAdd.ARM64 (subtract_with_borrow)
open Crypto.P256.PointLoad.ARM64 (modulusLimbs)
open Sign.ARM64 (Kept compareScalar)
open ECDH.ARM64 (Reads)

private theorem subCarry (a b : Word) (c : Bool) :
    (AddWithCarry64 a (~~~b) c).2.c = !(subWord a b (!c)).2 := by
  simpa only [Bool.not_not] using (subtract_with_borrow a b (!c)).2

private theorem compare_scalar (s : State) :
    let t := runDecoded compareScalar s
    t.pstate.c = !(subLimbs (modulusLimbs s) (limbs s)).2 ∧
    t.regs = s.regs ∧ Kept 16 s t := by
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  all_goals simp (config := {decide := true})
    [compareScalar,runDecoded,execInstWithSvc,execAddSubShift,execAddSubCarry,evalAddSub,
     shiftVal,shift64,State.readReg,State.writeReg,limbs,modulusLimbs,subLimbs,subCarry,
     Reg.x9,Reg.x10,Reg.x11,Reg.x12,Reg.x13,Reg.x14,Reg.x15,Reg.x16,
     State.readReg64,RegFile.read,State.setPState,State.advancePC,BitVec.add_assoc]

theorem load_half (s : State) (h : Reads s.mem (s.pc + 4924#64)) :
    let t := runDecoded loadHalf s
    modulusLimbs t = readLimbs s.mem (s.pc + 4924#64) ∧ limbs t = limbs s ∧ Kept 12 s t := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  simp (config := {decide := true}) [loadHalf, readLimbs, runDecoded, execInstWithSvc,
    execLdp, checkAddrSPAligned, AddrMode.baseReg, checkRegSPAligned, evalAddrMode, Memory.readSized,
    State.writeReg, State.writeReg64, State.readReg64, State.advancePC,
    RegFile.read, RegFile.write, BitVec.add_assoc] at a b c d ⊢
  simp [a,b,c,d,BitVec.add_assoc]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try rfl
  all_goals try simp (config := {decide := true}) [State.readReg64, RegFile.read]
  intro i lo hi
  have h13 : i ≠ 13#5 := by bv_omega
  have h14 : i ≠ 14#5 := by bv_omega
  have h15 : i ≠ 15#5 := by bv_omega
  have h16 : i ≠ 16#5 := by bv_omega
  have h17 : i ≠ 17#5 := by bv_omega
  simp [h13, h14, h15, h16, h17]


theorem half_effect (s : State) (h : Reads s.mem (s.pc + 4924#64)) (live : s.status = .Running) :
    let t := runDecoded (loadHalf ++ compareScalar) s
    GateResult s t (s.pc + 28#64) ∧
    t.pstate.c = !(subLimbs (readLimbs s.mem (s.pc + 4924#64)) (limbs s)).2 := by
  obtain ⟨hs,v,k⟩ := load_half s h
  obtain ⟨c,regs,t⟩ := compare_scalar (runDecoded loadHalf s)
  simp only [run_append]
  rw [hs,v] at c
  refine ⟨⟨⟨t.stack.trans k.stack,(t.saved 20 (by decide) (by decide)).trans (k.saved 20 (by decide) (by decide)),
    (t.saved 21 (by decide) (by decide)).trans (k.saved 21 (by decide) (by decide)),
    (t.saved 22 (by decide) (by decide)).trans (k.saved 22 (by decide) (by decide)),
    (t.saved 26 (by decide) (by decide)).trans (k.saved 26 (by decide) (by decide)),
    (t.saved 23 (by decide) (by decide)).trans (k.saved 23 (by decide) (by decide)),
    (t.saved 18 (by decide) (by decide)).trans (k.saved 18 (by decide) (by decide)),
    t.live.trans (k.live.trans live)⟩,?_,t.memory.trans k.memory,?_⟩,c⟩
  · simp only [limbs,State.readReg64,regs]; exact v
  · rw [t.pc,k.pc,BitVec.add_assoc]; rfl

end Crypto.Secp256k1.Verify.ARM64
