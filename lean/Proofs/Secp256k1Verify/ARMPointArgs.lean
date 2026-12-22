import Proofs.Secp256k1Verify.PointStage
import Proofs.Secp256k1Verify.ARMBlocks
import Proofs.Secp256k1Verify.ARMArgs

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses addWithCarry64_add)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.Secp256k1.PointDouble.ARM64 (move)

open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs : Stage → List Instr
  | .generator => [addImm .x2 .sp 192,addImm .x1 .sp 672,addImm .x0 .sp 96]
  | .peer => [addImm .x2 .sp 288,addImm .x1 .sp 704,addImm .x0 .sp 0]
  | .combine => [addImm .x0 .sp 192,addImm .x1 .sp 288,addImm .x2 .sp 384]
  | .normalize => [addImm .x0 .sp 384,addImm .x1 .sp 480]

def pointOffset : Stage → Nat
  | .generator => 600
  | .peer => 616
  | .combine => 632
  | .normalize => 648

def pointFirst : Stage → Nat
  | .generator => 150
  | .peer => 154
  | .combine => 158
  | .normalize => 162

def pointWidth : Stage → BitVec 64
  | .generator => 12
  | .peer => 12
  | .combine => 12
  | .normalize => 8

theorem point_bytes : ∀ stage : Stage,
    span (pointFirst stage) (pointArgs stage).length = pointArgs stage ∧
    (pointOffset stage,pointFirst stage,(pointArgs stage).length) ∈ blocks := by
  intro stage
  cases stage <;> decide +kernel

structure PointPrepared (stage : Stage) (s t : State) : Prop where
  first : t.readReg64 .x0 = s.sp + stage.left
  second : t.readReg64 .x1 = s.sp + stage.right
  product : stage ≠ .normalize → t.readReg64 .x2 = s.sp + stage.dst
  rptr : t.readReg64 .x19 = s.readReg64 .x19
  pc : t.pc = s.pc + pointWidth stage
  memory : t.mem = s.mem
  live : t.status = s.status
  stack : t.sp = s.sp
  saved : ∀ r : BitVec 5, 4#5 ≤ r → r ≠ 19#5 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r)

theorem point_effect_args (stage : Stage) (s : State) :
    PointPrepared stage s (runDecoded (pointArgs stage) s) := by
  cases stage <;> constructor
  all_goals try
    intro r hr h19
    have h0 : r ≠ 0#5 := by bv_omega
    have h1 : r ≠ 1#5 := by bv_omega
    have h2 : r ≠ 2#5 := by bv_omega
    have h3 : r ≠ 3#5 := by bv_omega
  all_goals simp (config := {decide := true}) [Stage.left,Stage.right,Stage.dst,pointWidth,pointArgs,runDecoded,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,
    State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,addWithCarry64_add, *]

theorem point_args_public (stage : Stage) {s t : State} (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents (pointArgs stage) s = decodedEvents (pointArgs stage) t := by
  cases stage
  all_goals simp (config := {decide := true}) [pointArgs,decodedEvents,instructionObservation,dataAccesses,addImm,execInstWithSvc,
    execAddSubImm,evalAddSub,State.readReg,State.readReg64,State.writeReg,
    State.writeReg64,State.advancePC,RegFile.write,BitVec.add_assoc,pc,sp]

theorem point_args_replay (stage : Stage) {base s} (pc : s.pc = base + BitVec.ofNat 64 (pointOffset stage))
    (code : (program base ()).CodeLoaded s.mem) (live : s.status = .Running) :
    LinkedExecution (program base) s (decodedEvents (pointArgs stage) s)
      (runDecoded (pointArgs stage) s) := by
  have h := block_checked (point_bytes stage).2 (point_bytes stage).1
  obtain ⟨_,path⟩ := fragment_replay h pc code ((point_effect_args _ s).live.trans live)
  rw [← path.decoded_events]
  exact replay_linked (imageAt := program base) (routine := ()) path (checkStraightLine_permitted h)

end Crypto.Secp256k1.Verify.ARM64
