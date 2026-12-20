import Proofs.P256Verify.ARMDecodePair
import Proofs.P256Verify.ARMPointKeep

namespace Crypto.P256.Verify.ARM64
open Arm64 (State)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Arm64
open Crypto.ARM64.Imported (runDecoded instructionObservation dataAccesses)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine_permitted)
open ECDH.ARM64 (run_append)
def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ Coordinates m p r

structure Lifted (base : BitVec 64) (s t : State) : Prop where
  pc : t.pc = base + 64#64
  stack : t.sp = localSP s
  digest : t.readReg64 .x20 = s.readReg64 .x1
  signature : t.readReg64 .x21 = s.readReg64 .x2
  output : t.readReg64 .x22 = s.readReg64 .x3
  order : t.readReg64 .x26 = base + 5336#64
  test : decodedValue (ECDH.basePoint (initialKey s)) (t.readReg64 .x0) t.mem (localSP s)
  platform : t.readReg64 .x18 = s.readReg64 .x18
  live : t.status = .Running

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base s events t}

theorem Decoded.result (h : Decoded base s events t) : Lifted base s t := by
  have ret := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.restored.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · exact ret.restored.stack.trans h.start.sp
  · exact (ret.restored.registers 3).trans ((call.saved 20 (by decide)).trans p.digest)
  · exact (ret.restored.registers 4).trans ((call.saved 21 (by decide)).trans p.signature)
  · exact (ret.restored.registers 5).trans ((call.saved 22 (by decide)).trans p.output)
  · exact (ret.restored.registers 9).trans ((call.saved 26 (by decide)).trans p.order)
  · have v := ret.value
    have key : PointLoad.ARM64.initialKey (liftStart s) = initialKey s := h.start.key
    rw [key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    unfold decodedValue
    cases e : ECDH.basePoint (initialKey s) with
    | none => rw [e] at v;exact v
    | some q =>
      rw [e] at v
      have eq := v.2
      exact ⟨v.1,⟨congrArg PointAdd.Point.x eq,congrArg PointAdd.Point.y eq,congrArg PointAdd.Point.z eq⟩⟩
  · exact (PointLoad.ARM64.platform_frame h.run).platform.trans ((call.saved 18 (by decide)).trans p.platform)
  · exact ret.live

theorem Decoded.update (h : Decoded base s events t) :
    BufferUpdate (framed s).mem t.mem (localSP s) 928 0 96 := by
  have ret := h.finish
  have c := h.start
  have frameAt : PointLoad.ARM64.stackAt (liftStart s) = substack (localSP s) 0 224 := by
    rw [PointLoad.ARM64.stackAt,c.sp,Space.stack_zero]
  apply BufferUpdate.child c.space (by decide) (link := 0) (bytes := 224) (by decide)
  intro p stack output _
  have same : t.mem.cells p = (liftStart s).mem.cells p := by
    apply ret.frame
    change ¬ ((PointLoad.ARM64.stackAt (liftStart s)).Contains p ∨ (PointLoad.ARM64.outputAt (liftStart s)).Contains p)
    rw [frameAt,c.output]
    exact not_or_intro stack output
  rw [same,c.called.memory,(pointed_effect c.initial).memory]

theorem Decoded.window (h : Decoded base s events t)
    (w : NativeWindow (framed s).mem (localSP s) 928) : NativeWindow t.mem (localSP s) 928 := by
  have before : NativeWindow (liftStart s).mem (localSP s) 928 := by
    rw [h.start.called.memory,(pointed_effect h.start.initial).memory]
    exact w
  exact before.keep (Sign.ARM64.linked_grants h.run)

end Crypto.P256.Verify.ARM64
