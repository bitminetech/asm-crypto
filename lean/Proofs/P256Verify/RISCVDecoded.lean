import Proofs.P256Verify.RISCVDecodePair
import Proofs.P256Verify.RISCVPointKeep

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 430000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
def decodedValue (q : Option PointMul.Point) (code : BitVec 64) (m : Arm64.Memory)
    (p : BitVec 64) : Prop :=
  match q with
  | none => code = 5#64
  | some r => code = 0#64 ∧ Coordinates m p r

structure Lifted (base : BitVec 64) (s t : CPU) : Prop where
  pc : t.pc = base + 80#64
  stack : t.reg 2 = localSP s
  digest : t.reg 18 = s.reg 11
  signature : t.reg 19 = s.reg 12
  output : t.reg 20 = s.reg 13
  order : t.reg 25 = base + 6816#64
  test : decodedValue (ECDH.basePoint (initialKey s)) (t.reg 10) t.mem (localSP s)

attribute [local irreducible] liftStart framed pointed initialKey decodedValue
variable {base s events t}

theorem Decoded.result (h : Decoded base s events t) : Lifted base s t := by
  have ret := h.finish
  have call := h.start.called
  have p := pointed_effect h.start.initial
  constructor
  · exact ret.pc.trans (call.link.trans (by rw [BitVec.add_assoc];rfl))
  · exact ret.stack.trans h.start.sp
  · exact (ret.restored 3).trans ((call.saved 18 (by decide)).trans p.digest)
  · exact (ret.restored 4).trans ((call.saved 19 (by decide)).trans p.signature)
  · exact (ret.restored 5).trans ((call.saved 20 (by decide)).trans p.output)
  · exact (ret.restored 10).trans ((call.saved 25 (by decide)).trans p.order)
  · have v := ret.value
    have key : ECDH.RISCV64.initialKey (liftStart s) = initialKey s := h.start.key
    rw [key,h.start.output] at v
    simp only [slotAt,BitVec.add_zero] at v
    unfold decodedValue
    cases e : ECDH.basePoint (initialKey s) with
    | none => rw [e] at v;exact v
    | some q =>
      rw [e] at v
      have eq := v.2
      exact ⟨v.1,⟨congrArg PointAdd.Point.x eq,congrArg PointAdd.Point.y eq,congrArg PointAdd.Point.z eq⟩⟩
theorem Decoded.update (h : Decoded base s events t) :
    BufferUpdate (framed s).mem t.mem (localSP s) 992 0 96 := by
  have ret := h.finish
  have c := h.start
  have frameAt : PointLoad.RISCV64.stackAt (liftStart s) = substack (localSP s) 0 272 := by
    rw [PointLoad.RISCV64.stackAt,c.sp,Space.stack_zero]; rfl
  apply BufferUpdate.child c.space (by decide) (link := 0) (bytes := 272) (by decide)
  intro p stack output _
  have same : t.mem.cells p = (liftStart s).mem.cells p := by
    apply ret.frame
    change ¬ ((PointLoad.RISCV64.outputAt (liftStart s)).Contains p ∨ (PointLoad.RISCV64.stackAt (liftStart s)).Contains p)
    rw [frameAt,c.output]
    exact not_or_intro output stack
  rw [same,c.called.memory,(pointed_effect c.initial).memory]

theorem Decoded.window (h : Decoded base s events t)
    (w : NativeWindow (framed s).mem (localSP s) 992) : NativeWindow t.mem (localSP s) 992 := by
  have before : NativeWindow (liftStart s).mem (localSP s) 992 := by
    rw [h.start.called.memory,(pointed_effect h.start.initial).memory]
    exact w
  exact linked_window h.run before

end Crypto.P256.Verify.RISCV64
