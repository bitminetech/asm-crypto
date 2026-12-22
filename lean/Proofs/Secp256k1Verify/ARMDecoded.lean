import Proofs.Secp256k1Verify.ARMDecodePair
import Proofs.Secp256k1Verify.ARMPointKeep

namespace Crypto.Secp256k1.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
open Decompress (PointView point_view)

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

attribute [local irreducible] LiftX.lift LiftX.ARM64.inputBytes LiftX.pointBytes PointAdd.encode

private theorem decode_result (v : State) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.ARM64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.ARM64.inputBytes v)) code m (LiftX.ARM64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.ARM64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.ARM64.outputBuffer v).base := by
    unfold LiftX.ARM64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.ARM64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge (LiftX.lift _) rfl


structure Lifted (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 64#64
  stack : t.sp = localSP s
  digest : t.readReg64 .x20 = s.readReg64 .x1
  signature : t.readReg64 .x21 = s.readReg64 .x2
  output : t.readReg64 .x22 = s.readReg64 .x3
  order : t.readReg64 .x26 = base + 4792#64
  test : decodedValue (LiftX.lift (initialKey s)) (t.readReg64 .x0) t.mem (localSP s)
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base s events t}

theorem Decoded.result (h : Decoded base s events t) : Lifted base s t := by
  obtain ⟨u,res,ret⟩ := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · exact ret.stack.trans h.start.sp
  · exact (ret.saved 3).trans ((call.saved 20 (by decide)).trans p.digest)
  · exact (ret.saved 4).trans ((call.saved 21 (by decide)).trans p.signature)
  · exact (ret.saved 5).trans ((call.saved 22 (by decide)).trans p.output)
  · exact (ret.saved 9).trans ((call.saved 26 (by decide)).trans p.order)
  · have v := decode_result _ _ _ res.value
    rw [h.start.key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    rw [ret.status,ret.memory]
    exact v
  · exact (LiftX.ARM64.platform_frame h.run).platform.trans ((call.saved 18 (by decide)).trans p.platform)
  · exact ret.live

theorem Decoded.update (h : Decoded base s events t) :
    BufferUpdate (framed s).mem t.mem (localSP s) 928 0 96 := by
  obtain ⟨u,res,ret⟩ := h.finish
  have c := h.start
  have frameAt : LiftX.ARM64.stackBuffer (liftStart s) = substack (localSP s) 0 480 := by
    rw [LiftX.ARM64.stackBuffer,c.sp,Space.stack_zero]
  apply BufferUpdate.child c.space (by decide) (link := 0) (bytes := 480) (by decide)
  intro p stack output _
  have same : t.mem.cells p = (liftStart s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬ (LiftX.ARM64.stackBuffer (liftStart s)).Contains p
      rw [frameAt]; exact stack
    · change ¬ (LiftX.ARM64.outputBuffer (liftStart s)).Contains p
      rw [c.output]; exact output
  rw [same,c.called.memory,(pointed_effect c.initial).memory]

theorem Decoded.window (h : Decoded base s events t)
    (w : NativeWindow (framed s).mem (localSP s) 928) : NativeWindow t.mem (localSP s) 928 := by
  have before : NativeWindow (liftStart s).mem (localSP s) 928 := by
    rw [h.start.called.memory,(pointed_effect h.start.initial).memory]
    exact w
  exact before.keep (Sign.ARM64.linked_grants h.run)

end Crypto.Secp256k1.Verify.ARM64
