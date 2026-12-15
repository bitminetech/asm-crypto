import Proofs.Secp256k1ECDH.ARMLiftPair
import Proofs.Secp256k1ECDH.ARMPrefix
import Proofs.Secp256k1ECDH.ARMPublicTrace

namespace Crypto.Secp256k1.ECDH.ARM64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append frameEnterEvents saveCode save_code_events enter_code
  enteredState)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)
open Crypto.Secp256k1.PointMul.ARM64 (aligned_saves)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (decodedEvents_length)

structure PublicInputs (s t : State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  peer : s.readReg64 .x0 = t.readReg64 .x0
  input : s.readReg64 .x1 = t.readReg64 .x1
  output : s.readReg64 .x2 = t.readReg64 .x2
  ret : s.readReg64 .lr = t.readReg64 .lr
  peerBytes : initialKey s = initialKey t
  acceptance : valid (inputValue s) = valid (inputValue t)

private theorem frame_event {base : BitVec 64} {s : State} (c : Initial base s) :
    decodedEvents (callerEnter 288) s = frameEnterEvents s.pc s.sp 96#64 ++
      [⟨s.pc + 28#64, s.pc + 32#64, s.sp - 96#64, s.sp - 384#64, []⟩] := by
  rw [callerEnter, decodedEvents_append, save_code_events _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c),
    enter_code _ _ c.aligned (aligned_saves c.aligned) (entry_spill_grant c)]
  change frameEnterEvents s.pc s.sp 96#64 ++ [instructionObservation (subImm .sp .sp 288) (enteredState s 96#64)] = _
  unfold instructionObservation
  change frameEnterEvents s.pc s.sp 96#64 ++
    [⟨(enteredState s 96#64).pc, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).pc,
     (enteredState s 96#64).sp, (Crypto.ChaCha20.ARM64.execute (subImm .sp .sp 288) (enteredState s 96#64)).sp, []⟩] = _
  rw [reserve_locals]
  have p : (reserveLocals (enteredState s 96#64) 288).pc = s.pc + 32#64 := by
    change s.pc + 28#64 + 4#64 = _
    bv_omega
  have sp : (reserveLocals (enteredState s 96#64) 288).sp = s.sp - 384#64 := by
    change s.sp - 96#64 - 288#64 = _
    bv_omega
  rw [p, sp]
  rfl

theorem start_public {base : BitVec 64} {s t : State} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) : startEvents s = startEvents t := by
  have fs := framed_effect cs
  have ft := framed_effect ct
  have pub : PublicRegisters [] (framed s) (framed t) := by
    refine ⟨?_,?_,by simp⟩
    · rw [fs.pc,ft.pc,same.pc]
    · rw [fs.stack,ft.stack,same.stack]
  have moves := flow_trace (fixedRegisters [] pointerCode) (code := pointerCode) (by decide +kernel)
    pub (pointed cs).2 (pointed ct).2
  have sp : (beforeLoad s).sp = (beforeLoad t).sp := by
    unfold beforeLoad
    rw [(pointer_effect _).stack,(pointer_effect _).stack,pub.stack]
  have branch : instructionObservation loadJump (beforeLoad s) =
      instructionObservation loadJump (beforeLoad t) :=
    Crypto.AES128CTR.ARM64.call_observation_public _ ((pointed cs).1.trans (pointed ct).1.symm) sp
  unfold startEvents
  rw [frame_event cs,frame_event ct,same.pc,same.stack,branch,moves]

private theorem peer_event (t : State) :
    instructionObservation peerGate t = ⟨t.pc,(execute peerGate t).pc,t.sp,(execute peerGate t).sp,[]⟩ := rfl

theorem peer_bound {events : List InstructionObservation} (n : events.length ≤ LiftX.ARM64.stepBound) (s t : State) :
    (peerEvents s events t).length ≤ LiftX.ARM64.stepBound + 26 := by
  simp only [peerEvents,startEvents,List.length_append,decodedEvents_length,List.length_singleton]
  change 8 + 5 + 1 + events.length + 1 ≤ LiftX.ARM64.stepBound + 26
  omega

attribute [local irreducible] LiftX.lift initialKey

theorem validated_pair {base : BitVec 64} {s t : State} (cs : Initial base s) (ct : Initial base t)
    (ps : Placement base s) (pt : Placement base t) (ls : LiftRequirements base s) (lt : LiftRequirements base t)
    (same : PublicInputs s t) :
    ∃ x y events, LinkedExecution (imagesAt base) s events x ∧ LinkedExecution (imagesAt base) t events y ∧
      PeerResult base s x ∧ PeerResult base t y ∧ events.length ≤ LiftX.ARM64.stepBound + 26 := by
  obtain ⟨x,events,left,obs,ru⟩ := ls.run_lift cs
  obtain ⟨y,other,right,obs2,rv⟩ := lt.run_lift ct
  have bound := lift_bound obs
  have eqTrace := lift_run_public ls lt cs ct same.stack same.peer same.peerBytes obs obs2
  subst other
  obtain ⟨px,rx⟩ := peer_run cs left ru
  obtain ⟨py,ry⟩ := peer_run ct right rv
  have pc : (execute peerGate x).pc = (execute peerGate y).pc := by
    have hx := rx.value
    have hy := ry.value
    rw [same.peerBytes] at hx
    cases h : basePoint (initialKey t) <;> rw [h] at hx hy <;> exact hx.1.trans hy.1.symm
  have eq : peerEvents s events x = peerEvents t events y := by
    unfold peerEvents
    rw [start_public cs ct same,peer_event,peer_event,pc,ru.pc,rv.pc,ru.stack,rv.stack,rx.stack,ry.stack,same.stack]
  rw [← eq] at py
  exact ⟨_,_,_,px,py,rx,ry,peer_bound bound s x⟩

end Crypto.Secp256k1.ECDH.ARM64
