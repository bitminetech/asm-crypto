import Proofs.Secp256k1Sign.ARMPointValues
import Proofs.Secp256k1PointAffine.ARMWrapperTrace

namespace Crypto.Secp256k1.Sign.ARM64.Affine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {os base s t y z u v}
    (p : PointPrepared false s y) (c : Entered os (pointSite false) base y u)
    (d : PointPrepared false t z) (f : Entered os (pointSite false) base z v)
    (eq : s.sp = t.sp) : PointAffine.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 616#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 712#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    c.link.trans f.link.symm⟩

structure Ready (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (q : PointMul.Point) : Prop where
  access : PointAccess os base false s
  env : Context (base + destination os .affine) (s.sp) (pointEntry os false s)
  link : base.toNat % 4 = 0
  coords : Coordinates s.mem (s.sp + 616#64) q

variable {os base s t q q₂ u v events}

theorem Ready.invoke (h : Ready os base s q) : PointAffine.ARM64.Invocation (base + destination os .affine) (pointEntry os false s) :=
  invocation h.access.setup h.access.called h.access.live h.link h.env
    (affine_bounds h.access.setup h.access.called h.coords)

structure Path (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (q : PointMul.Point)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready os base s q
  launch : LinkedExecution (program os base) s (pointEvents os false s) (pointEntry os false s)
  child : LinkedExecution (PointAffine.ARM64.imageAt (base + destination os .affine)) (pointEntry os false s) events u
  result : PointAffine.ARM64.Result (pointEntry os false s) u before.invoke.inputPoint
  count : events.length ≤ 121067

theorem Path.value (h : Path os base s q events u) :
    (readLimbs u.mem (s.sp + 712#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 :=
  affine_x h.before.access.setup h.before.access.called h.before.coords h.before.invoke h.result

theorem paired (h : Ready os base s q) (g : Ready os base t q₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path os base s q events u ∧ Path os base t q₂ events v ∧
      (pointEvents os false s) ++ events = (pointEvents os false t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,shape⟩ :=
    h.invoke.execute_pair_transcript g.invoke same
  have bound : events.length ≤ 121067 := by
    obtain ⟨mid,power,eq⟩ := shape
    rw [eq]
    exact PointAffine.ARM64.transcript_bound _ mid (base := (base + destination os .affine)) power
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Sign.ARM64.Affine
