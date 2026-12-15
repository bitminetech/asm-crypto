import Proofs.Secp256k1Decompress.ARMLiftRun

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlices_disjoint)
open Crypto.P256.PointLoad (read_limbs_on read_word_on)
open Crypto.P256.PointLoad.ARM64 (Readable Writable)

open Arm64
open Crypto.ChaCha20.ARM64 (execute)

def peerGate : Instr := .cbz .W64 true .x0 96#64

theorem peer_step (s : State) :
    execute peerGate s = s.setPC (s.pc + if s.readReg64 .x0 = 0#64 then 4#64 else 96#64) := by
  by_cases h : s.readReg64 .x0 = 0#64
  · have read : s.readReg .W64 .x0 = 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]
  · have read : s.readReg .W64 .x0 ≠ 0#64 := by simpa [State.readReg64, State.readReg] using h
    simp [peerGate, execute, execInstWithSvc, read, h, State.advancePC, State.setPC]

def gateCode := [peerGate]

def tested (t : State) := runDecoded gateCode t
def gateTrace (t : State) := Crypto.HMACSHA256.ARM64.decodedEvents gateCode t

structure Tested (base : BitVec 64) (s u : State) : Prop where
  pc : u.pc = base + (if u.readReg64 .x0 = 0#64 then 56#64 else 148#64)
  stack : u.sp = (localsArea s).base
  destination : u.readReg64 .x20 = (outputBuffer s).base
  frame : sameOutside s u
  saved : savedIntact s u
  value : liftValue s u
  live : u.status = .Running

attribute [local irreducible] liftValue decodedValue LiftX.lift

theorem Invocation.test_lift {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (r : AfterLift base s u) :
    LinkedExecution (imagesAt base) u (gateTrace u) (tested u) ∧ Tested base s (tested u) := by
  have step : tested u = u.setPC (u.pc + if u.readReg64 .x0 = 0#64 then 4#64 else 96#64) :=
    peer_step u
  have live : (tested u).status = .Running := by rw [step]; exact r.live
  refine ⟨c.block path (off := 52) (ops := gateCode) (by decide +kernel) r.pc live,?_⟩
  rw [step]
  refine ⟨?_,r.stack,r.destination,r.frame,r.spills,?_,r.live⟩
  · change u.pc + (if u.readReg64 .x0 = 0#64 then 4#64 else 96#64) =
      base + (if u.readReg64 .x0 = 0#64 then 56#64 else 148#64)
    rw [r.pc,BitVec.add_assoc]
    split <;> rfl
  · simp only [liftValue,State.setPC]
    simpa only [liftValue] using r.value

theorem Tested.reject {base : BitVec 64} {s t : State} (r : Tested base s t)
    (bad : LiftX.lift (inputBytes s) = none) : t.readReg64 .x0 = 5#64 ∧ t.pc = base + 148#64 := by
  have code := r.value
  simp only [liftValue,bad,decodedValue] at code
  exact ⟨code,by rw [r.pc,code,if_neg (by decide)]⟩

theorem Tested.accept {base : BitVec 64} {s t : State} (r : Tested base s t)
    {q : PointMul.Point} (ok : LiftX.lift (inputBytes s) = some q) :
    t.pc = base + 56#64 ∧ PointView t.mem (projective s).base q := by
  have code := r.value
  simp only [liftValue,ok,decodedValue] at code
  exact ⟨by rw [r.pc,code.1,if_pos rfl],code.2⟩

end Crypto.Secp256k1.Decompress.ARM64
