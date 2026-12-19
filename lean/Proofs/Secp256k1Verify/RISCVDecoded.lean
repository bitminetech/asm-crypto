import Proofs.Secp256k1Verify.RISCVDecodePair
import Proofs.Secp256k1Verify.RISCVPointKeep

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Decompress (PointView point_view)

def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ PointView m p r

attribute [local irreducible] LiftX.lift LiftX.RISCV64.inputBytes LiftX.pointBytes PointAdd.encode

private theorem decode_result (v : CPU) (code : BitVec 64) (m : Arm64.Memory)
    (val : LiftX.RISCV64.agrees v code m) :
    decodedValue (LiftX.lift (LiftX.RISCV64.inputBytes v)) code m (LiftX.RISCV64.outputBuffer v).base := by
  have bridge (q : Option PointMul.Point)
      (eq : LiftX.reference (LiftX.RISCV64.inputBytes v) = q.map PointAdd.encode) :
      decodedValue q code m (LiftX.RISCV64.outputBuffer v).base := by
    unfold LiftX.RISCV64.agrees at val
    rw [eq] at val
    cases q with
    | none => exact val
    | some r =>
      change code = 0#64 ∧ LiftX.pointBytes m (LiftX.RISCV64.outputBuffer v).base = PointAdd.encode r at val
      exact And.intro val.1 (point_view val.2)
  exact bridge (LiftX.lift _) rfl


structure Lifted (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 80#64
  stack : t.reg 2 = localSP s
  digest : t.reg 18 = s.reg 11
  signature : t.reg 19 = s.reg 12
  output : t.reg 20 = s.reg 13
  order : t.reg 25 = base + 6176#64
  test : decodedValue (LiftX.lift (initialKey s)) (t.reg 10) t.mem (localSP s)

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base s events t}

theorem Decoded.result (h : Decoded base s events t) : Lifted base s t := by
  obtain ⟨u,res,ret⟩ := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · exact ret.stack.trans h.start.sp
  · exact (ret.restored 3).trans ((call.saved 18 (by decide)).trans p.digest)
  · exact (ret.restored 4).trans ((call.saved 19 (by decide)).trans p.signature)
  · exact (ret.restored 5).trans ((call.saved 20 (by decide)).trans p.output)
  · exact (ret.restored 10).trans ((call.saved 25 (by decide)).trans p.order)
  · have v := decode_result _ _ _ res.value
    rw [h.start.key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    rw [ret.status,ret.memory]
    exact v

theorem Decoded.update (h : Decoded base s events t) :
    BufferUpdate (framed s).mem t.mem (localSP s) 992 0 96 := by
  obtain ⟨u,res,ret⟩ := h.finish
  have c := h.start
  have frameAt : LiftX.RISCV64.stackBuffer (liftStart s) = substack (localSP s) 0 544 := by
    rw [LiftX.RISCV64.stackBuffer,c.sp,Space.stack_zero]
  apply BufferUpdate.child c.space (by decide) (link := 0) (bytes := 544) (by decide)
  intro p stack output _
  have same : t.mem.cells p = (liftStart s).mem.cells p := by
    rw [ret.memory]
    apply res.frame.unchanged
    · change ¬ (LiftX.RISCV64.stackBuffer (liftStart s)).Contains p
      rw [frameAt]; exact stack
    · change ¬ (LiftX.RISCV64.outputBuffer (liftStart s)).Contains p
      rw [c.output]; exact output
  rw [same,c.called.memory,(pointed_effect c.initial).memory]

theorem Decoded.window (h : Decoded base s events t)
    (w : NativeWindow (framed s).mem (localSP s) 992) : NativeWindow t.mem (localSP s) 992 := by
  have before : NativeWindow (liftStart s).mem (localSP s) 992 := by
    rw [h.start.called.memory,(pointed_effect h.start.initial).memory]
    exact w
  exact linked_window h.run before

end Crypto.Secp256k1.Verify.RISCV64
