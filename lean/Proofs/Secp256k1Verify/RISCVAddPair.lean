import Proofs.Secp256k1Verify.RISCVAddCall
import Proofs.Secp256k1PointMul.RISCVChildTrace
import Proofs.Secp256k1PointAdd.RISCVBounds
import Proofs.Secp256k1Verify.RISCVPointValues
import Proofs.Secp256k1PointMul.RISCVPublic

namespace Crypto.Secp256k1.Verify.RISCV64.Combine
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)

set_option maxHeartbeats 2800000
set_option maxRecDepth 26000

attribute [local irreducible] pointEntry pointSetup pointEvents PointMul.reference

theorem public_inputs {base s t y z u v}
    (p : PointPrepared .combine s y) (c : Entered (pointSite .combine) base y u)
    (d : PointPrepared .combine t z) (f : Entered (pointSite .combine) base z v)
    (eq : s.reg 2 = t.reg 2) : PointAdd.RISCV64.SamePublic u v := by
  exact ⟨(c.saved 2 (by decide)).trans ((p.saved 2 (by decide)).trans (eq.trans ((f.saved 2 (by decide)).trans (d.saved 2 (by decide))).symm)),
    ((c.saved 10 (by decide)).trans p.first).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved 10 (by decide)).trans d.first).symm),
    ((c.saved 11 (by decide)).trans p.second).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved 11 (by decide)).trans d.second).symm),
    ((c.saved 12 (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved 12 (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (s : CPU) (k : PointMul.Point) (q : PointMul.Point) : Prop where
  access : PointAccess base .combine s
  env : Multiply.Context (base + destination .multiply) (s.reg 2) (pointEntry .combine s)
  link : base.toNat % 2 = 0
  left : Coordinates s.mem (s.reg 2 + 192#64) k
  right : Coordinates s.mem (s.reg 2 + 288#64) q

variable {base s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base s k q) : PointAdd.RISCV64.Invocation (PointMul.RISCV64.addBase (base + destination .multiply)) (pointEntry .combine s) :=
  invocation h.access.setup h.access.called h.env

structure Path (base : BitVec 64) (s : CPU) (k : PointMul.Point) (q : PointMul.Point)
    (events : List (List Crypto.RISCV64.Access)) (u : CPU) : Prop where
  before : Ready base s k q
  launch : Replay (program base) s (pointEvents .combine s) (pointEntry .combine s)
  child : Replay (PointMul.RISCV64.imagesAt (base + destination .multiply)) (pointEntry .combine s) events u
  result : PointAdd.RISCV64.Result (pointEntry .combine s) u k q
  count : events.length ≤ PointAdd.RISCV64.instructionBound
  outside : ∀ p, ¬(PointAdd.RISCV64.reserved (pointEntry .combine s)).Contains p → ¬(PointAdd.RISCV64.outputBuffer (pointEntry .combine s)).Contains p → u.mem.cells p = (pointEntry .combine s).mem.cells p

theorem Path.value (h : Path base s k q events u) :
    Coordinates u.mem (s.reg 2 + 384#64) (PointAdd.reference k q) := by
  have ptr : (pointEntry .combine s).reg 12#5 = s.reg 2 + 384#64 := (h.before.access.called.saved 12 (by decide)).trans (h.before.access.setup.product (by decide))
  have raw := h.result.value
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem Ready.first (h : Ready base s k q) :
    PointAdd.RISCV64.pointAt (pointEntry .combine s) ((pointEntry .combine s).reg 10#5) = PointAdd.RISCV64.residues k := by
  have ptr : (pointEntry .combine s).reg 10#5 = s.reg 2 + 192#64 := (h.access.called.saved 10 (by decide)).trans h.access.setup.first
  have raw := (point_locals h.access.setup h.access.called).point 192 (by decide) h.left
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem Ready.second (h : Ready base s k q) :
    PointAdd.RISCV64.pointAt (pointEntry .combine s) ((pointEntry .combine s).reg 11#5) = PointAdd.RISCV64.residues q := by
  have ptr : (pointEntry .combine s).reg 11#5 = s.reg 2 + 288#64 := (h.access.called.saved 11 (by decide)).trans h.access.setup.second
  have raw := (point_locals h.access.setup h.access.called).point 288 (by decide) h.right
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem Ready.run (h : Ready base s k q) :
    ∃ u last, Path base s k q (PointAdd.RISCV64.invocationTrace (Crypto.BlsFp6Mul.RISCV64.view (PointAdd.RISCV64.borrowScope (PointMul.RISCV64.addBase (base + destination .multiply)) (pointEntry .combine s)) (pointEntry .combine s)) last) u ∧
      PointMul.RISCV64.AddData (base + destination .multiply) (Crypto.BlsFp6Mul.RISCV64.view (PointAdd.RISCV64.borrowScope (PointMul.RISCV64.addBase (base + destination .multiply)) (pointEntry .combine s)) (pointEntry .combine s)) last := by
  have link : (pointEntry .combine s).reg 1#5 &&& ~~~(1#64) = (pointEntry .combine s).reg 1#5 := by
    erw [h.access.called.link]
    change (base + 1606#64 + 4#64) &&& ~~~(1#64) = base + 1606#64 + 4#64
    apply Crypto.Poly1305.RISCV64.align_link
    have := h.link
    bv_omega
  obtain ⟨out,last,run,res,frame,data⟩ := PointMul.RISCV64.execute_add h.invoke k q h.first h.second (fun r => h.env.codeExtent (.add r)) link
  exact ⟨out,last,⟨h,point_replay h.access,run,res,PointAdd.RISCV64.invocation_bound _ _,fun p a b => frame p (fun w => w.elim a b)⟩,data⟩

theorem paired (h : Ready base s k q) (g : Ready base t k₂ q₂) (eq : s.reg 2 = t.reg 2) :
    ∃ u v events, Path base s k q events u ∧ Path base t k₂ q₂ events v ∧
      (pointEvents .combine s) ++ events = (pointEvents .combine t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,l,left,p⟩ := h.run
  obtain ⟨v,m,right,d⟩ := g.run
  have e := PointAdd.RISCV64.linked_trace_public p.invocation d.invocation ⟨same.stack,same.input,same.second,same.output,same.returnAddress⟩
    p.body d.body p.exit d.exit
  rw [← e] at right
  exact ⟨u,v,_,left,right,by rw [point_public h.access g.access]⟩

end Crypto.Secp256k1.Verify.RISCV64.Combine
