import Proofs.Secp256k1Verify.RISCVPointValues
import Proofs.Secp256k1PointMul.RISCVPublic

namespace Crypto.Secp256k1.Verify.RISCV64.Multiply
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .generator s y) (c : Entered (pointSite .generator) base y u)
    (d : PointPrepared .generator t z) (f : Entered (pointSite .generator) base z v)
    (eq : s.reg 2 = t.reg 2) : PointMul.RISCV64.PublicInput u v := by
  exact ⟨(c.saved 2 (by decide)).trans ((p.saved 2 (by decide)).trans (eq.trans ((f.saved 2 (by decide)).trans (d.saved 2 (by decide))).symm)),
    ((c.saved 10 (by decide)).trans p.first).trans ((congrArg (fun z => z + 96#64) eq).trans ((f.saved 10 (by decide)).trans d.first).symm),
    ((c.saved 11 (by decide)).trans p.second).trans ((congrArg (fun z => z + 672#64) eq).trans ((f.saved 11 (by decide)).trans d.second).symm),
    ((c.saved 12 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved 12 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : CPU) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base .generator s
  env : Context (base + destination .multiply) (s.reg 2) (pointEntry .generator s)
  link : base.toNat % 2 = 0
  cells : Coordinates s.mem (s.reg 2 + 96#64) q
  scalar : (readLimbs s.mem (s.reg 2 + 672#64)).value = k

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointMul.RISCV64.Invocation (base + destination .multiply) (pointEntry .generator s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (s : CPU) (k : Nat) (q : PointMul.Point)
    (events : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  before : Ready base s k q
  launch : Replay (program base) s (pointEvents .generator s) (pointEntry .generator s)
  child : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) (pointEntry .generator s) events u
  result : PointMul.RISCV64.Result (pointEntry .generator s) u (PointMul.reference k q)
  count : events.length ≤ PointMul.RISCV64.instructionBound

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.reg 2 + 192#64) (PointMul.reference k q) :=
  generator_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.reg 2 = t.reg 2) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .generator s) ++ events = (pointEvents .generator t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := generator_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := generator_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.RISCV64.execute_pair_bounded h.invoke g.invoke q q₂ left right same
  erw [key] at ra
  erw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access]⟩

end Crypto.Secp256k1.Verify.RISCV64.Multiply

namespace Crypto.Secp256k1.Verify.RISCV64.Peer
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .peer s y) (c : Entered (pointSite .peer) base y u)
    (d : PointPrepared .peer t z) (f : Entered (pointSite .peer) base z v)
    (eq : s.reg 2 = t.reg 2) : PointMul.RISCV64.PublicInput u v := by
  exact ⟨(c.saved 2 (by decide)).trans ((p.saved 2 (by decide)).trans (eq.trans ((f.saved 2 (by decide)).trans (d.saved 2 (by decide))).symm)),
    ((c.saved 10 (by decide)).trans p.first).trans ((congrArg (fun z => z + 0#64) eq).trans ((f.saved 10 (by decide)).trans d.first).symm),
    ((c.saved 11 (by decide)).trans p.second).trans ((congrArg (fun z => z + 704#64) eq).trans ((f.saved 11 (by decide)).trans d.second).symm),
    ((c.saved 12 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved 12 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : CPU) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base .peer s
  env : Multiply.Context (base + destination .multiply) (s.reg 2) (pointEntry .peer s)
  link : base.toNat % 2 = 0
  cells : Coordinates s.mem (s.reg 2 + 0#64) q
  scalar : (readLimbs s.mem (s.reg 2 + 704#64)).value = k

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointMul.RISCV64.Invocation (base + destination .multiply) (pointEntry .peer s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (s : CPU) (k : Nat) (q : PointMul.Point)
    (events : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  before : Ready base s k q
  launch : Replay (program base) s (pointEvents .peer s) (pointEntry .peer s)
  child : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) (pointEntry .peer s) events u
  result : PointMul.RISCV64.Result (pointEntry .peer s) u (PointMul.reference k q)
  count : events.length ≤ PointMul.RISCV64.instructionBound

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.reg 2 + 288#64) (PointMul.reference k q) :=
  peer_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.reg 2 = t.reg 2) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .peer s) ++ events = (pointEvents .peer t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := peer_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := peer_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.RISCV64.execute_pair_bounded h.invoke g.invoke q q₂ left right same
  erw [key] at ra
  erw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access]⟩

end Crypto.Secp256k1.Verify.RISCV64.Peer
