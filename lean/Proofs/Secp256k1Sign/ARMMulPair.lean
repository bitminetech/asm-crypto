import Proofs.Secp256k1Sign.ARMPointValues
import Proofs.Secp256k1PointMul.ARMTrace

namespace Crypto.Secp256k1.Sign.ARM64.Multiply
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Arm64 (State)
open Crypto.ARM64.Linked (LinkedExecution)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {os base s t y z u v}
    (p : PointPrepared true s y) (c : Entered os (pointSite true) base y u)
    (d : PointPrepared true t z) (f : Entered os (pointSite true) base z v)
    (eq : s.sp = t.sp) : PointMul.ARM64.SameEntry u v := by
  exact ⟨c.target.trans f.target.symm,
    c.stack.trans (p.stack.trans (eq.trans (f.stack.trans d.stack).symm)),
    ((c.saved 1 (by decide)).trans p.second).trans ((congrArg (fun z => z + 488#64) eq).trans ((f.saved 1 (by decide)).trans d.second).symm),
    ((c.saved 0 (by decide)).trans p.first).trans ((congrArg (fun z => z + 520#64) eq).trans ((f.saved 0 (by decide)).trans d.first).symm),
    ((c.saved 2 (by decide)).trans (p.product rfl)).trans ((congrArg (fun z => z + 616#64) eq).trans ((f.saved 2 (by decide)).trans (d.product rfl)).symm),
    c.link.trans f.link.symm⟩

structure Ready (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (k : Nat) : Prop where
  access : PointAccess os base true s
  env : Context (base + destination os .multiply) (s.sp) (pointEntry os true s)
  cells : ConstantSlots s.mem (s.sp)
  scalar : (readLimbs s.mem (s.sp + 488#64)).value = k

variable {os base s t k k₂ u v events}

theorem Ready.invoke (h : Ready os base s k) : PointMul.ARM64.Invocation (base + destination os .multiply) (pointEntry os true s) :=
  invocation h.access.setup h.access.called h.access.live h.env

structure Path (os : SignImage.ARM64.System) (base : BitVec 64) (s : State) (k : Nat)
    (events : List Crypto.ARM64.Imported.InstructionObservation) (u : State) : Prop where
  before : Ready os base s k
  launch : LinkedExecution (program os base) s (pointEvents os true s) (pointEntry os true s)
  child : LinkedExecution (PointMul.ARM64.imageAt (base + destination os .multiply)) (pointEntry os true s) events u
  result : PointMul.ARM64.Result (pointEntry os true s) u k generator
  count : events.length ≤ 4460354

theorem Path.value (h : Path os base s k events u) :
    Coordinates u.mem (s.sp + 616#64) (PointMul.reference k generator) :=
  mul_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready os base s k) (g : Ready os base t k₂) (eq : s.sp = t.sp) :
    ∃ u v events, Path os base s k events u ∧ Path os base t k₂ events v ∧
      (pointEvents os true s) ++ events = (pointEvents os true t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := mul_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := mul_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    h.invoke.execute_pair_bounded g.invoke same generator generator left right
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Sign.ARM64.Multiply
