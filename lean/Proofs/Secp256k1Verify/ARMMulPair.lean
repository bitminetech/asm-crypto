import Proofs.Secp256k1Verify.ARMPointValues
import Proofs.Secp256k1PointMul.ARMTrace

namespace Crypto.Secp256k1.Verify.ARM64.Multiply
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .generator s y) (c : Entered (pointSite .generator) base y u)
    (d : PointPrepared .generator t z) (f : Entered (pointSite .generator) base z v)
    (eq : s.sp = t.sp) : PointMul.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 672#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 96#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 2 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved 2 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : State) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base .generator s
  env : Context (base + destination .multiply) (s.sp) (pointEntry .generator s)
  cells : Coordinates s.mem (s.sp + 96#64) q
  scalar : (readLimbs s.mem (s.sp + 672#64)).value = k

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointMul.ARM64.Invocation (base + destination .multiply) (pointEntry .generator s) :=
  invocation h.access.setup h.access.called h.access.live h.env

structure Path (base : BitVec 64) (s : State) (k : Nat) (q : PointMul.Point)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready base s k q
  launch : LinkedExecution (program base) s (pointEvents .generator s) (pointEntry .generator s)
  child : LinkedExecution (PointMul.ARM64.imageAt (base + destination .multiply)) (pointEntry .generator s) events u
  result : PointMul.ARM64.Result (pointEntry .generator s) u k q
  count : events.length ≤ 4460354

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.sp + 192#64) (PointMul.reference k q) :=
  generator_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .generator s) ++ events = (pointEvents .generator t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := generator_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := generator_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    h.invoke.execute_pair_bounded g.invoke same q q₂ left right
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.ARM64.Multiply

namespace Crypto.Secp256k1.Verify.ARM64.Peer
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .peer s y) (c : Entered (pointSite .peer) base y u)
    (d : PointPrepared .peer t z) (f : Entered (pointSite .peer) base z v)
    (eq : s.sp = t.sp) : PointMul.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 704#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 0#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 2 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved 2 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : State) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base .peer s
  env : Multiply.Context (base + destination .multiply) (s.sp) (pointEntry .peer s)
  cells : Coordinates s.mem (s.sp + 0#64) q
  scalar : (readLimbs s.mem (s.sp + 704#64)).value = k

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointMul.ARM64.Invocation (base + destination .multiply) (pointEntry .peer s) :=
  invocation h.access.setup h.access.called h.access.live h.env

structure Path (base : BitVec 64) (s : State) (k : Nat) (q : PointMul.Point)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready base s k q
  launch : LinkedExecution (program base) s (pointEvents .peer s) (pointEntry .peer s)
  child : LinkedExecution (PointMul.ARM64.imageAt (base + destination .multiply)) (pointEntry .peer s) events u
  result : PointMul.ARM64.Result (pointEntry .peer s) u k q
  count : events.length ≤ 4460354

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.sp + 288#64) (PointMul.reference k q) :=
  peer_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .peer s) ++ events = (pointEvents .peer t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := peer_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := peer_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    h.invoke.execute_pair_bounded g.invoke same q q₂ left right
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.ARM64.Peer
