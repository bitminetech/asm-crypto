import Proofs.Ed25519PointAdd.ARM64Code
import Proofs.Ed25519PointEncode.ARM64FieldReplay

namespace Crypto.Ed25519.PointAdd.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_effect linkedBranch_replays)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted)
open Crypto.Ed25519.PointEncode.ARM64 (branchLinked)

def slotAddress (base : BitVec 64) (s : State) : Slot → BitVec 64
  | .coefficient => base + BitVec.ofNat 64 coefficientOffset
  | .local off => s.sp + BitVec.ofNat 64 off
  | .output off => s.readReg64 .x19 + BitVec.ofNat 64 off

def prepared (i : Cursor) (s : State) := runDecoded (argumentCode i) s

def displacement (i : Cursor) : BitVec 64 :=
  BitVec.ofNat 64 (fieldOffset (stage i).operation) - BitVec.ofNat 64 (callStart i + 12)

def childEntry (i : Cursor) (s : State) := linkedBranch (prepared i s) (displacement i)

structure Arguments (s t : State) (i : Cursor) : Prop where
  left : t.readReg64 .x0 = slotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).left
  right : t.readReg64 .x1 = slotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).right
  dst : t.readReg64 .x2 = slotAddress (s.pc - BitVec.ofNat 64 (callStart i)) s (stage i).dst
  frame : t.readReg64 .x19 = s.readReg64 .x19
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + BitVec.ofNat 64 (fieldOffset (stage i).operation - callStart i)
  link : t.readReg64 .lr = s.pc + 16#64
  preparedPC : (prepared i s).pc = s.pc + 12#64

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4500000 in
theorem arguments (i : Cursor) (s : State) : Arguments s (childEntry i s) i := by
  fin_cases i <;> constructor <;>
    simp (config := {decide := true}) [childEntry, prepared, argumentCode, displacement, callStart,
      setup, stage, stages, fieldOffset, mulOffset, addOffset, subOffset, coefficientOffset, slotAddress, linkedBranch,
      runDecoded, Arm64.execInstWithSvc, Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal,
      Arm64.shift64, Arm64.evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      BitVec.add_assoc] <;> bv_omega

set_option maxRecDepth 10000 in
theorem dispatch {base : BitVec 64} {s : State} (i : Cursor)
    (pc : s.pc = base + BitVec.ofNat 64 (callStart i))
    (text : (program base).CodeLoaded s.mem) (live : s.status = .Running) :
    ∃ events, LinkedExecution (fun _ : Unit => program base) s events (childEntry i s) ∧
      events.length = 4 ∧
      events = Crypto.AES128CTR.ARM64.preparedCallEvents (argumentCode i) (displacement i) s := by
  have a := arguments i s
  have awake : (prepared i s).status = .Running :=
    (linkedBranch_effect (prepared i s) (displacement i)).status.symm.trans (a.status.trans live)
  obtain ⟨ev, trace⟩ := fragment_replay (calls_decode i).1 pc text awake
  have code := trace.keeps_code (checkStraightLine_permitted (calls_decode i).1) text
  have callPc : (prepared i s).pc = base + BitVec.ofNat 64 (callStart i + 12) := by
    rw [a.preparedPC, pc, BitVec.ofNat_add, BitVec.add_assoc]
  have fits : callStart i + 12 < 2^64 := by have := i.isLt; unfold callStart; omega
  have branch := linkedBranch_replays instructions base (prepared i s) (callStart i + 12)
    (displacement i) fits (calls_decode i).2 callPc code awake
  have args := Crypto.ARM64.Linked.replay_linked (imageAt := fun _ : Unit => program base) (routine := ()) trace
    (checkStraightLine_permitted (calls_decode i).1)
  refine ⟨_, args.append (branchLinked branch), ?_, ?_⟩
  · rw [List.length_append, trace.event_count]
    change (argumentCode i).length + 1 = 4
    fin_cases i <;> decide +kernel
  · rw [trace.decoded_events]
    rfl

end Crypto.Ed25519.PointAdd.ARM64
