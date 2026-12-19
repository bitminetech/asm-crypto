import Proofs.Secp256k1Verify.RISCVPointValues
import Proofs.Secp256k1PointAffine.RISCVTraceBound

namespace Crypto.Secp256k1.Verify.RISCV64.Affine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .normalize s y) (c : Entered (pointSite .normalize) base y u)
    (d : PointPrepared .normalize t z) (f : Entered (pointSite .normalize) base z v)
    (eq : s.reg 2 = t.reg 2) : PointAffine.RISCV64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    (c.saved 2 (by decide)).trans ((p.saved 2 (by decide)).trans (eq.trans ((f.saved 2 (by decide)).trans (d.saved 2 (by decide))).symm)),
    ((c.saved 11 (by decide)).trans p.second).trans ((congrArg (fun z => z + 480#64) eq).trans ((f.saved 11 (by decide)).trans d.second).symm),
    ((c.saved 10 (by decide)).trans p.first).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved 10 (by decide)).trans d.first).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : CPU) (q : PointMul.Point) : Prop where
  access : PointAccess base .normalize s
  env : Context (base + destination .affine) (s.reg 2) (pointEntry .normalize s)
  link : base.toNat % 2 = 0
  coords : Coordinates s.mem (s.reg 2 + 384#64) q

variable {base s t q q₂ u v events}

theorem Ready.invoke (h : Ready base s q) : PointAffine.RISCV64.Invocation (base + destination .affine) (pointEntry .normalize s) :=
  invocation h.access.setup h.access.called h.link h.env
    (affine_bounds h.access.setup h.access.called h.coords)

structure Path (base : BitVec 64) (s : CPU) (q : PointMul.Point)
    (events : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  before : Ready base s q
  launch : Replay (program base) s (pointEvents .normalize s) (pointEntry .normalize s)
  child : Replay (PointAffine.RISCV64.imagesAt (base + destination .affine)) (pointEntry .normalize s) events u
  result : PointAffine.RISCV64.Result (pointEntry .normalize s) u before.invoke.inputPoint
  count : events.length ≤ PointAffine.RISCV64.stepBound

theorem Path.value (h : Path base s q events u) :
    (readLimbs u.mem (s.reg 2 + 480#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 :=
  affine_x h.before.access.setup h.before.access.called h.before.coords h.before.invoke h.result

theorem paired (h : Ready base s q) (g : Ready base t q₂) (eq : s.reg 2 = t.reg 2) :
    ∃ u v events, Path base s q events u ∧ Path base t q₂ events v ∧
      (pointEvents .normalize s) ++ events = (pointEvents .normalize t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,shape⟩ :=
    h.invoke.execute_pair_transcript g.invoke same
  have bound : events.length ≤ PointAffine.RISCV64.stepBound := by
    obtain ⟨mid,power,eq⟩ := shape
    rw [eq]
    exact PointAffine.RISCV64.transcript_bound _ mid (base := (base + destination .affine)) power
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access]⟩

end Crypto.Secp256k1.Verify.RISCV64.Affine
