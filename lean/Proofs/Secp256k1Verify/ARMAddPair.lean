import Proofs.Secp256k1Verify.ARMAddCall
import Proofs.Secp256k1PointAdd.ARMTrace
import Proofs.Secp256k1Verify.ARMPointValues
import Proofs.Secp256k1PointMul.ARMTrace

namespace Crypto.Secp256k1.Verify.ARM64.Combine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .combine s y) (c : Entered (pointSite .combine) base y u)
    (d : PointPrepared .combine t z) (f : Entered (pointSite .combine) base z v)
    (eq : s.sp = t.sp) : PointAdd.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    ((c.saved 2 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved 2 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : State) (k : PointMul.Point) (q : PointMul.Point) : Prop where
  access : PointAccess base .combine s
  env : Multiply.Context (base + destination .multiply) (s.sp) (pointEntry .combine s)
  left : Coordinates s.mem (s.sp + 192#64) k
  right : Coordinates s.mem (s.sp + 288#64) q

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointAdd.ARM64.Invocation (PointMul.ARM64.addBase (base + destination .multiply)) (pointEntry .combine s) :=
  invocation h.access.setup h.access.called h.access.live h.env

structure Path (base : BitVec 64) (s : State) (k : PointMul.Point) (q : PointMul.Point)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready base s k q
  launch : LinkedExecution (program base) s (pointEvents .combine s) (pointEntry .combine s)
  child : LinkedExecution (PointAdd.ARM64.imageAt (PointMul.ARM64.addBase (base + destination .multiply))) (pointEntry .combine s) events u
  result : PointAdd.ARM64.Result (pointEntry .combine s) u k q
  count : events.length ≤ 7630

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.sp + 384#64) (PointAdd.reference k q) := by
  have ptr : (PointAdd.ARM64.outputBuffer (pointEntry .combine s)).base = s.sp + 384#64 := (h.before.access.called.saved 2 (by decide)).trans (h.before.access.setup.product (by decide))
  have raw := h.result.output
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem Ready.first (h : Ready base s k q) :
    PointAdd.ARM64.readPoint (pointEntry .combine s) ((PointAdd.ARM64.inputBuffer (pointEntry .combine s)).base) = PointAdd.ARM64.residues k := by
  have ptr : (PointAdd.ARM64.inputBuffer (pointEntry .combine s)).base = s.sp + 192#64 := (h.access.called.saved 0 (by decide)).trans h.access.setup.first
  have raw := (point_locals h.access.setup h.access.called).point 192 (by decide) h.left
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem Ready.second (h : Ready base s k q) :
    PointAdd.ARM64.readPoint (pointEntry .combine s) ((PointAdd.ARM64.secondBuffer (pointEntry .combine s)).base) = PointAdd.ARM64.residues q := by
  have ptr : (PointAdd.ARM64.secondBuffer (pointEntry .combine s)).base = s.sp + 288#64 := (h.access.called.saved 1 (by decide)).trans h.access.setup.second
  have raw := (point_locals h.access.setup h.access.called).point 288 (by decide) h.right
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .combine s) ++ events = (pointEvents .combine t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointAdd.ARM64.execute_pair h.invoke g.invoke same k q k₂ q₂ h.first h.second g.first g.second
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.ARM64.Combine
