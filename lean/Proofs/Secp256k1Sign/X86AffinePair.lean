import Proofs.Secp256k1Sign.X86PointValues
import Proofs.Secp256k1PointAffine.X86TraceBound

namespace Crypto.Secp256k1.Sign.X86_64.Affine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open X86
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline (Authority)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {os base s t y z u v}
    (p : PointPrepared false s y) (c : Entered os (pointSite false) base y u)
    (d : PointPrepared false t z) (f : Entered os (pointSite false) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointAffine.X86_64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 616#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 712#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    c.link.trans f.link.symm⟩

structure Ready (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (q : PointMul.Point) : Prop where
  access : PointAccess os base a false s
  env : Context (base + destination os .affine) (s.regs.get .rsp) a (pointEntry os false s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite false)) + 5#64) = true
  coords : Coordinates (byteView s.mem) (s.regs.get .rsp + 616#64) q

variable {os base a b s t q q₂ u v events}

theorem Ready.invoke (h : Ready os base a s q) : PointAffine.X86_64.Invocation (base + destination os .affine) a (pointEntry os false s) :=
  invocation h.access.setup h.access.called h.link h.env
    (affine_bounds h.access.setup h.access.called h.coords)

structure Path (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (q : PointMul.Point)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready os base a s q
  launch : LinkedReplay (family os base) a s (pointEvents os false s) (pointEntry os false s)
  child : LinkedReplay (PointAffine.X86_64.family (base + destination os .affine)) a (pointEntry os false s) events u
  result : PointAffine.X86_64.Result (pointEntry os false s) u before.invoke.inputPoint
  count : events.length ≤ PointAffine.X86_64.stepBound

theorem Path.value (h : Path os base a s q events u) :
    (readLimbs (byteView u.mem) (s.regs.get .rsp + 712#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 :=
  affine_x h.before.access.setup h.before.access.called h.before.coords h.before.invoke h.result

theorem paired (h : Ready os base a s q) (g : Ready os base b t q₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path os base a s q events u ∧ Path os base b t q₂ events v ∧
      (pointEvents os false s) ++ events = (pointEvents os false t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,shape⟩ :=
    h.invoke.execute_pair_transcript g.invoke same
  have bound : events.length ≤ PointAffine.X86_64.stepBound := by
    obtain ⟨mid,power,eq⟩ := shape
    rw [eq]
    exact PointAffine.X86_64.transcript_bound _ mid (base := (base + destination os .affine)) power
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Sign.X86_64.Affine
