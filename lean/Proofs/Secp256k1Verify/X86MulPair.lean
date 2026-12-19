import Proofs.Secp256k1Verify.X86PointValues
import Proofs.Secp256k1PointMul.X86Public

namespace Crypto.Secp256k1.Verify.X86_64.Multiply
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
    (p : PointPrepared .generator s y) (c : Entered (pointSite .generator) base y u)
    (d : PointPrepared .generator t z) (f : Entered (pointSite .generator) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointMul.X86_64.SamePublic u v := by
  exact ⟨by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdx (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 192#64) eq).trans ((f.saved .rdx (by decide)).trans (d.product (by decide))).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 672#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 96#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base a .generator s
  env : Context (base + destination .multiply) (s.regs.get .rsp) a (pointEntry .generator s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .generator)) + 5#64) = true
  cells : Coordinates (byteView s.mem) (s.regs.get .rsp + 96#64) q
  scalar : (readLimbs (byteView s.mem) (s.regs.get .rsp + 672#64)).value = k

variable {base a b s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base a s k q) : PointMul.X86_64.Invocation (base + destination .multiply) a (pointEntry .generator s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat) (q : PointMul.Point)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready base a s k q
  launch : LinkedReplay (family base) a s (pointEvents .generator s) (pointEntry .generator s)
  child : LinkedReplay (PointMul.X86_64.family (base + destination .multiply)) a (pointEntry .generator s) events u
  result : PointMul.X86_64.Result (pointEntry .generator s) u (PointMul.reference k q)
  count : events.length ≤ PointMul.X86_64.instructionBound

theorem Path.value (h : Path base a s k q events u) :
    Coordinates (byteView u.mem) (s.regs.get .rsp + 192#64) (PointMul.reference k q) :=
  generator_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base a s k q) (g : Ready base b t k₂ q₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path base a s k q events u ∧ Path base b t k₂ q₂ events v ∧
      (pointEvents .generator s) ++ events = (pointEvents .generator t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := generator_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := generator_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.X86_64.execute_pair_bounded h.invoke g.invoke q q₂ left right same
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.X86_64.Multiply

namespace Crypto.Secp256k1.Verify.X86_64.Peer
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
    (p : PointPrepared .peer s y) (c : Entered (pointSite .peer) base y u)
    (d : PointPrepared .peer t z) (f : Entered (pointSite .peer) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointMul.X86_64.SamePublic u v := by
  exact ⟨by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdx (by decide)).trans (p.product (by decide))).trans ((congrArg (fun z => z + 288#64) eq).trans ((f.saved .rdx (by decide)).trans (d.product (by decide))).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 704#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 0#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    c.link.trans f.link.symm⟩

structure Ready (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat) (q : PointMul.Point) : Prop where
  access : PointAccess base a .peer s
  env : Multiply.Context (base + destination .multiply) (s.regs.get .rsp) a (pointEntry .peer s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite .peer)) + 5#64) = true
  cells : Coordinates (byteView s.mem) (s.regs.get .rsp + 0#64) q
  scalar : (readLimbs (byteView s.mem) (s.regs.get .rsp + 704#64)).value = k

variable {base a b s t k k₂ q q₂ u v events}

theorem Ready.invoke (h : Ready base a s k q) : PointMul.X86_64.Invocation (base + destination .multiply) a (pointEntry .peer s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat) (q : PointMul.Point)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready base a s k q
  launch : LinkedReplay (family base) a s (pointEvents .peer s) (pointEntry .peer s)
  child : LinkedReplay (PointMul.X86_64.family (base + destination .multiply)) a (pointEntry .peer s) events u
  result : PointMul.X86_64.Result (pointEntry .peer s) u (PointMul.reference k q)
  count : events.length ≤ PointMul.X86_64.instructionBound

theorem Path.value (h : Path base a s k q events u) :
    Coordinates (byteView u.mem) (s.regs.get .rsp + 288#64) (PointMul.reference k q) :=
  peer_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready base a s k q) (g : Ready base b t k₂ q₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path base a s k q events u ∧ Path base b t k₂ q₂ events v ∧
      (pointEvents .peer s) ++ events = (pointEvents .peer t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := peer_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := peer_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.X86_64.execute_pair_bounded h.invoke g.invoke q q₂ left right same
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Verify.X86_64.Peer
