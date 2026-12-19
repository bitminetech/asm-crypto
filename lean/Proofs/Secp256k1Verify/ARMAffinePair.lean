import Proofs.Secp256k1Verify.ARMPointValues
import Proofs.Secp256k1PointAffine.ARMWrapperTrace

namespace Crypto.Secp256k1.Verify.ARM64.Affine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .normalize s y) (c : Entered (pointSite .normalize) base y u)
    (d : PointPrepared .normalize t z) (f : Entered (pointSite .normalize) base z v)
    (eq : s.sp = t.sp) : PointAffine.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 480#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : State) (q : PointMul.Point) : Prop where
  access : PointAccess base .normalize s
  env : Context (base + destination .affine) (s.sp) (pointEntry .normalize s)
  link : base.toNat % 4 = 0
  coords : Coordinates s.mem (s.sp + 384#64) q

variable {base s t q q₂ u v events}

theorem Ready.invoke (h : Ready base s q) : PointAffine.ARM64.Invocation (base + destination .affine) (pointEntry .normalize s) :=
  invocation h.access.setup h.access.called h.access.live h.link h.env
    (affine_bounds h.access.setup h.access.called h.coords)

structure Path (base : BitVec 64) (s : State) (q : PointMul.Point)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready base s q
  launch : LinkedExecution (program base) s (pointEvents .normalize s) (pointEntry .normalize s)
  child : LinkedExecution (PointAffine.ARM64.imageAt (base + destination .affine)) (pointEntry .normalize s) events u
  result : PointAffine.ARM64.Result (pointEntry .normalize s) u before.invoke.inputPoint
  count : events.length ≤ 121067

theorem Path.value (h : Path base s q events u) :
    (readLimbs u.mem (s.sp + 480#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 :=
  affine_x h.before.access.setup h.before.access.called h.before.coords h.before.invoke h.result

theorem paired (h : Ready base s q) (g : Ready base t q₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path base s q events u ∧ Path base t q₂ events v ∧
      (pointEvents .normalize s) ++ events = (pointEvents .normalize t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,shape⟩ :=
    h.invoke.execute_pair_transcript g.invoke same
  have bound : events.length ≤ 121067 := by
    obtain ⟨mid,power,eq⟩ := shape
    rw [eq]
    exact PointAffine.ARM64.transcript_bound _ mid (base := (base + destination .affine)) power
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.ARM64.Affine
