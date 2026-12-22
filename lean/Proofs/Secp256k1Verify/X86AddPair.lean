import Proofs.Secp256k1Verify.X86AddCall
import Proofs.Secp256k1PointMul.X86ChildTrace
import Proofs.Secp256k1PointAdd.X86Bounds
import Proofs.Secp256k1Verify.X86PointValues
import Proofs.Secp256k1PointMul.X86Public

namespace Crypto.Secp256k1.Verify.X86_64.Combine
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
    (p : PointPrepared .combine s y) (c : Entered (pointSite .combine) base y u)
    (d : PointPrepared .combine t z) (f : Entered (pointSite .combine) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointAdd.X86_64.SamePublic u v := by
  exact ⟨by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    ((c.saved .rdx (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 384#64) eq).trans ((f.saved .rdx (by decide)).trans (d.product (by decide))).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (a : Authority) (s : Cpu) (k : PointMul.Point) (q : PointMul.Point) : Prop where
  access : PointAccess base a .combine s
  env : Multiply.Context (base + destination .multiply) (s.regs.get .rsp) a (pointEntry .combine s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .combine)) + 5#64) = true
  left : Coordinates (byteView s.mem) (s.regs.get .rsp + 192#64) k
  right : Coordinates (byteView s.mem) (s.regs.get .rsp + 288#64) q

variable {base a b s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base a s k q) : PointAdd.X86_64.Invocation (PointMul.X86_64.addBase (base + destination .multiply)) a (pointEntry .combine s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (a : Authority) (s : Cpu) (k : PointMul.Point) (q : PointMul.Point)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready base a s k q
  launch : LinkedReplay (family base) a s (pointEvents .combine s) (pointEntry .combine s)
  child : LinkedReplay (PointMul.X86_64.family (base + destination .multiply)) a (pointEntry .combine s) events u
  result : PointAdd.X86_64.Result (pointEntry .combine s) u k q
  count : events.length ≤ PointAdd.X86_64.instructionBound
  outside : ∀ p, ¬(PointAdd.X86_64.reserved (pointEntry .combine s)).Contains p → ¬(PointAdd.X86_64.outputBuffer (pointEntry .combine s)).Contains p → u.mem.read p = (pointEntry .combine s).mem.read p

theorem Path.value (h : Path base a s k q events u) :
    Coordinates (byteView u.mem) (s.regs.get .rsp + 384#64) (PointAdd.reference k q) := by
  have ptr : (pointEntry .combine s).regs.get .rdx = s.regs.get .rsp + 384#64 := (h.before.access.called.saved .rdx (by decide)).trans (h.before.access.setup.product (by decide))
  have raw := h.result.value
  rw [ptr] at raw
  exact ⟨congrArg PointAdd.Point.x raw,congrArg PointAdd.Point.y raw,congrArg PointAdd.Point.z raw⟩

theorem Ready.first (h : Ready base a s k q) :
    PointAdd.X86_64.pointAt (pointEntry .combine s) ((pointEntry .combine s).regs.get .rdi) = PointAdd.X86_64.residues k := by
  have ptr : (pointEntry .combine s).regs.get .rdi = s.regs.get .rsp + 192#64 := (h.access.called.saved .rdi (by decide)).trans h.access.setup.first
  have raw := (point_locals h.access.setup h.access.called).point 192 (by decide) h.left
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem Ready.second (h : Ready base a s k q) :
    PointAdd.X86_64.pointAt (pointEntry .combine s) ((pointEntry .combine s).regs.get .rsi) = PointAdd.X86_64.residues q := by
  have ptr : (pointEntry .combine s).regs.get .rsi = s.regs.get .rsp + 288#64 := (h.access.called.saved .rsi (by decide)).trans h.access.setup.second
  have raw := (point_locals h.access.setup h.access.called).point 288 (by decide) h.right
  rw [ptr]
  exact congrArg₂ (fun x (yz : Nat × Nat) => PointAdd.Point.mk x yz.1 yz.2)
    raw.x (congrArg₂ Prod.mk raw.y raw.z)

theorem Ready.run (h : Ready base a s k q) :
    ∃ u last, Path base a s k q (PointAdd.X86_64.invocationTrace (pointEntry .combine s) last) u ∧
      ∃ allowed, PointMul.X86_64.AddData (base + destination .multiply) allowed (pointEntry .combine s) last := by
  let entry := pointEntry .combine s
  obtain ⟨last,grants,arith,pc,live,path,res⟩ := PointAdd.X86_64.execute_invocation entry k q (PointMul.X86_64.limit_add h.invoke) h.first h.second
  have called := PointMul.X86_64.embed_add (base := base + destination .multiply) path
  refine ⟨_,last,⟨h,point_replay h.access,PointMul.X86_64.widen called,res,PointAdd.X86_64.invocation_bound _ _,?_⟩,_,PointMul.X86_64.limit_add h.invoke,grants,arith,pc,live,res.running⟩
  exact fun p a b => called.keeps_unwritable p (fun w => w.2.elim a b)

theorem paired (h : Ready base a s k q) (g : Ready base b t k₂ q₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path base a s k q events u ∧ Path base b t k₂ q₂ events v ∧
      (pointEvents .combine s) ++ events = (pointEvents .combine t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨u,l,left,_,p⟩ := h.run
  obtain ⟨v,m,right,_,d⟩ := g.run
  have e := PointAdd.X86_64.linked_trace_public p.invocation d.invocation same
    p.grants d.grants p.arithmetic d.arithmetic p.exit d.exit p.live d.live p.returnedLive d.returnedLive
  rw [← e] at right
  exact ⟨u,v,_,left,right,by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.X86_64.Combine
