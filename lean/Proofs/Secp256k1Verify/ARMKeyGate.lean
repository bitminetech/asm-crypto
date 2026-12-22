import Proofs.Secp256k1Verify.ARMDecoded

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
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (checkStraightLine routineImage)
def peerGate : Instr := .cbz .W64 true .x0 704#64

theorem peer_step (s : State) :
    execute peerGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 704#64) := by
  by_cases h : s.readReg64 .x0 = 0#64
  · have read : s.readReg .W64 .x0 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x0 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.setPC]

def keyGate := [peerGate]

def tested (s : State) := runDecoded keyGate s

theorem keyGate_bytes : span 16 1 = keyGate := by decide +kernel

theorem keyGate_checked :
    checkStraightLine (routineImage VerifyImage.ARM64.instructions) 64 keyGate = true := by
  decide +kernel

structure KeyStart (base : BitVec 64) (u : State) : Prop where
  pc : u.pc = base + 64#64
  live : u.status = .Running
  image : (program base ()).CodeLoaded u.mem

variable {base s t}

theorem test_eq (s : State) :
    tested s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 704#64) := peer_step s

theorem KeyStart.replay (h : KeyStart base s) :
    LinkedExecution (program base) s (decodedEvents keyGate s) (tested s) := by
  have live : (tested s).status = .Running := by rw [test_eq]; exact h.live
  obtain ⟨_,path⟩ := fragment_replay keyGate_checked h.pc h.image live
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted keyGate_checked)

theorem KeyStart.public (h : KeyStart base s) (g : KeyStart base t)
    (stack : s.sp = t.sp) (result : s.readReg64 .x0 = t.readReg64 .x0) :
    decodedEvents keyGate s = decodedEvents keyGate t := by
  have event (u : State) : decodedEvents keyGate u =
      [⟨u.pc,(execute peerGate u).pc,u.sp,(execute peerGate u).sp,[]⟩] := rfl
  rw [event,event,peer_step,peer_step]
  simp only [State.setPC,stack,result,h.pc,g.pc]

end Crypto.Secp256k1.Verify.ARM64
