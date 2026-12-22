import Proofs.Secp256k1Sign.RISCVPointValues
import Proofs.Secp256k1PointMul.RISCVPublic

namespace Crypto.Secp256k1.Sign.RISCV64.Multiply
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared true s y) (c : Entered (pointSite true) base y u)
    (d : PointPrepared true t z) (f : Entered (pointSite true) base z v)
    (eq : s.reg 2 = t.reg 2) : PointMul.RISCV64.PublicInput u v := by
  exact ⟨(c.saved 2 (by decide)).trans ((p.saved 2 (by decide)).trans (eq.trans ((f.saved 2 (by decide)).trans (d.saved 2 (by decide))).symm)),
    ((c.saved 10 (by decide)).trans p.first).trans ((congrArg (fun z => z + 520#64) eq).trans ((f.saved 10 (by decide)).trans d.first).symm),
    ((c.saved 11 (by decide)).trans p.second).trans ((congrArg (fun z => z + 488#64) eq).trans ((f.saved 11 (by decide)).trans d.second).symm),
    ((c.saved 12 (by decide)).trans (p.product rfl)).trans ((congrArg (fun z => z + 616#64) eq).trans ((f.saved 12 (by decide)).trans (d.product rfl)).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : CPU) (k : Nat) : Prop where
  access : PointAccess base true s
  env : Context (base + destination .multiply) (s.reg 2) (pointEntry true s)
  link : base.toNat % 2 = 0
  cells : ConstantSlots s.mem (s.reg 2)
  scalar : (readLimbs s.mem (s.reg 2 + 488#64)).value = k

variable {base s t k k₂ u v events}

theorem Ready.invoke (h : Ready base s k) : PointMul.RISCV64.Invocation (base + destination .multiply) (pointEntry true s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (s : CPU) (k : Nat)
    (events : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  before : Ready base s k
  launch : Replay (program base) s (pointEvents true s) (pointEntry true s)
  child : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) (pointEntry true s) events u
  result : PointMul.RISCV64.Result (pointEntry true s) u (PointMul.reference k generator)
  count : events.length ≤ PointMul.RISCV64.instructionBound

theorem Path.value (h : Path base s k events u) :
    Coordinates u.mem (s.reg 2 + 616#64) (PointMul.reference k generator) :=
  mul_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base s k) (g : Ready base t k₂) (eq : s.reg 2 = t.reg 2) :
    ∃ u v events, Path base s k events u ∧ Path base t k₂ events v ∧
      (pointEvents true s) ++ events = (pointEvents true t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := mul_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := mul_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.RISCV64.execute_pair_bounded h.invoke g.invoke generator generator left right same
  erw [key] at ra
  erw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access]⟩

end Crypto.Secp256k1.Sign.RISCV64.Multiply
