import Proofs.P256ECDH.ARMPrefix
import Proofs.P256ECDH.ARMPublicTrace

namespace Crypto.P256.ECDH.ARM64

open Crypto.P256.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.AES128CTR.ARM64 (PublicRegisters needsFlags)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.P256.ModPow.ARM64 (PublicFlow fixedRegisters paired_flow checkedFlow operations)
open Crypto.P256.PointLoad.ARM64 (compareModulus)
open Crypto.ARM64.Imported (InstructionObservation instructionObservation)
open Crypto.HMACSHA256.ARM64 (decodedEvents_append frameEnterEvents saveCode save_code_events enter_code
  enteredState)
open Crypto.Poly1305.ARM64 (callerEnter subImm reserveLocals reserve_locals)
open Crypto.P256.PointMul.ARM64 (aligned_saves)

set_option maxRecDepth 22000
set_option maxHeartbeats 2400000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.P256.PointLoad.ARM64 (initialKey clipped Resources imageAt OrdinaryReturn)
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

theorem load_pair {base : BitVec 64} {s t : State} (cs : Initial base s) (ct : Initial base t)
    (same : PublicInputs s t) (a b : Resources (loadBase base))
    (ha : a.cpu = loadStart s) (hb : b.cpu = loadStart t) :
    PointLoad.ARM64.SamePublic (clipped a) (clipped b) ∧
    (clipped a).cpu.readReg64 .lr = base + 56#64 := by
  have l := load_started cs
  have r := load_started ct
  refine ⟨⟨?_,?_,?_,?_,?_⟩,?_⟩
  · change a.cpu.readReg64 .x0 = b.cpu.readReg64 .x0
    rw [ha,hb,l.peer,r.peer,same.peer]
  · change a.cpu.readReg64 .x1 = b.cpu.readReg64 .x1
    rw [ha,hb,l.target,r.target,same.stack]
  · change a.cpu.sp = b.cpu.sp
    rw [ha,hb,l.stack,r.stack,same.stack]
  · change a.cpu.readReg64 .lr = b.cpu.readReg64 .lr
    rw [ha,hb,l.link,r.link]
  · rw [clipped_key,clipped_key,ha,hb,load_key_same cs,load_key_same ct,same.peerBytes]
  · change a.cpu.readReg64 .lr = _
    rw [ha,l.link]

theorem after_loader {base : BitVec 64} {s : State} (c : Initial base s)
    (a : Resources (loadBase base)) (ha : a.cpu = loadStart s) {events out}
    (path : LinkedExecution (imageAt (loadBase base)) (clipped a).cpu events out)
    (ret : OrdinaryReturn (clipped a) out) :
    ∃ t, LinkedExecution (imagesAt base) s (peerEvents s events t) (execute peerGate t) ∧
      PeerResult base s (execute peerGate t) ∧ t.pc = base + 56#64 ∧ t.sp = s.sp - 384#64 := by
  obtain ⟨t,run,res⟩ := restore_peer a path ret
  rw [ha] at run res
  obtain ⟨full,ready⟩ := peer_run c run res
  exact ⟨t,full,ready,res.restored.pc.trans (load_started c).link,
    res.restored.stack.trans (load_started c).stack⟩

theorem peer_bound {events : List InstructionObservation} (n : events.length ≤ 2300) (s t : State) :
    (peerEvents s events t).length ≤ 2315 := by
  simp only [peerEvents,startEvents,List.length_append,decodedEvents_length,List.length_singleton]
  change 8 + 5 + 1 + events.length + 1 ≤ 2315
  omega

theorem validated_pair {base : BitVec 64} {s t : State} (cs : Initial base s) (ct : Initial base t)
    (ps : Placement base s) (pt : Placement base t) (ls : LoaderTable base s) (lt : LoaderTable base t)
    (same : PublicInputs s t) :
    ∃ x y events, LinkedExecution (imagesAt base) s events x ∧ LinkedExecution (imagesAt base) t events y ∧
      PeerResult base s x ∧ PeerResult base t y ∧ events.length ≤ 2315 := by
  obtain ⟨a,ha⟩ := resources cs ps ls
  obtain ⟨b,hb⟩ := resources ct pt lt
  obtain ⟨pub,link⟩ := load_pair cs ct same a b ha hb
  obtain ⟨events,u,v,left,right,ru,rv,bound⟩ := paired_loader pub link
  obtain ⟨x,px,rx,xpc,xsp⟩ := after_loader cs a ha left ru
  obtain ⟨y,py,ry,ypc,ysp⟩ := after_loader ct b hb right rv
  have pc : (execute peerGate x).pc = (execute peerGate y).pc := by
    have hx := rx.value
    have hy := ry.value
    rw [same.peerBytes] at hx
    cases h : basePoint (initialKey t) <;> rw [h] at hx hy <;> exact hx.1.trans hy.1.symm
  have eq : peerEvents s events x = peerEvents t events y := by
    unfold peerEvents
    rw [start_public cs ct same,peer_event,peer_event,pc,xpc,ypc,xsp,ysp,rx.stack,ry.stack,same.stack]
  rw [← eq] at py
  exact ⟨_,_,_,px,py,rx,ry,peer_bound bound s x⟩

end Crypto.P256.ECDH.ARM64
