import Proofs.Secp256k1Verify.X86PointValues
import Proofs.Secp256k1PointAffine.X86TraceBound

namespace Crypto.Secp256k1.Verify.X86_64.Affine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open X86
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Baseline (Authority)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .normalize s y) (c : Entered (pointSite .normalize) base y u)
    (d : PointPrepared .normalize t z) (f : Entered (pointSite .normalize) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointAffine.X86_64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 480#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (a : Authority) (s : Cpu) (q : PointMul.Point) : Prop where
  access : PointAccess base a .normalize s
  env : Context (base + destination .affine) (s.regs.get .rsp) a (pointEntry .normalize s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .normalize)) + 5#64) = true
  coords : Coordinates (byteView s.mem) (s.regs.get .rsp + 384#64) q

variable {base a b s t q q₂ u v events}

theorem Ready.invoke (h : Ready base a s q) : PointAffine.X86_64.Invocation (base + destination .affine) a (pointEntry .normalize s) :=
  invocation h.access.setup h.access.called h.link h.env
    (affine_bounds h.access.setup h.access.called h.coords)

structure Path (base : BitVec 64) (a : Authority) (s : Cpu) (q : PointMul.Point)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready base a s q
  launch : LinkedReplay (family base) a s (pointEvents .normalize s) (pointEntry .normalize s)
  child : LinkedReplay (PointAffine.X86_64.family (base + destination .affine)) a (pointEntry .normalize s) events u
  result : PointAffine.X86_64.Result (pointEntry .normalize s) u before.invoke.inputPoint
  count : events.length ≤ PointAffine.X86_64.stepBound

theorem Path.value (h : Path base a s q events u) :
    (readLimbs (byteView u.mem) (s.regs.get .rsp + 480#64)).value = (PointAffine.reference ⟨q.x,q.y,q.z⟩).1 :=
  affine_x h.before.access.setup h.before.access.called h.before.coords h.before.invoke h.result

theorem paired (h : Ready base a s q) (g : Ready base b t q₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path base a s q events u ∧ Path base b t q₂ events v ∧
      (pointEvents .normalize s) ++ events = (pointEvents .normalize t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,shape⟩ :=
    h.invoke.execute_pair_transcript g.invoke same
  have bound : events.length ≤ PointAffine.X86_64.stepBound := by
    obtain ⟨mid,power,eq⟩ := shape
    rw [eq]
    exact PointAffine.X86_64.transcript_bound _ mid (base := (base + destination .affine)) power
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.X86_64.Affine
