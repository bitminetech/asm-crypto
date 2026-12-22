import Proofs.Secp256k1Sign.X86PointValues
import Proofs.Secp256k1PointMul.X86Public

namespace Crypto.Secp256k1.Sign.X86_64.Multiply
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
    (p : PointPrepared true s y) (c : Entered os (pointSite true) base y u)
    (d : PointPrepared true t z) (f : Entered os (pointSite true) base z v)
    (eq : s.regs.get .rsp = t.regs.get .rsp) : PointMul.X86_64.SamePublic u v := by
  exact ⟨by
      rw [c.stack,f.stack,p.saved .rsp (by decide) (by decide) (by decide) (by decide),
        d.saved .rsp (by decide) (by decide) (by decide) (by decide),eq],
    ((c.saved .rdx (by decide)).trans (p.product rfl)).trans ((congrArg (fun z => z + 616#64) eq).trans ((f.saved .rdx (by decide)).trans (d.product rfl)).symm),
    ((c.saved .rsi (by decide)).trans p.second).trans ((congrArg (fun z => z + 488#64) eq).trans ((f.saved .rsi (by decide)).trans d.second).symm),
    ((c.saved .rdi (by decide)).trans p.first).trans ((congrArg (fun z => z + 520#64) eq).trans ((f.saved .rdi (by decide)).trans d.first).symm),
    c.link.trans f.link.symm⟩

structure Ready (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat) : Prop where
  access : PointAccess os base a true s
  env : Context (base + destination os .multiply) (s.regs.get .rsp) a (pointEntry os true s)
  link : X86.canonical (base + BitVec.ofNat 64 (site (pointSite true)) + 5#64) = true
  cells : ConstantSlots (byteView s.mem) (s.regs.get .rsp)
  scalar : (readLimbs (byteView s.mem) (s.regs.get .rsp + 488#64)).value = k

variable {os base a b s t k k₂ u v events}

theorem Ready.invoke (h : Ready os base a s k) : PointMul.X86_64.Invocation (base + destination os .multiply) a (pointEntry os true s) :=
  invocation h.access.setup h.access.called h.link h.env

structure Path (os : SignImage.X86_64.System) (base : BitVec 64) (a : Authority) (s : Cpu) (k : Nat)
    (events : List Crypto.X86_64.Event) (u : Cpu) : Prop where
  before : Ready os base a s k
  launch : LinkedReplay (family os base) a s (pointEvents os true s) (pointEntry os true s)
  child : LinkedReplay (PointMul.X86_64.family (base + destination os .multiply)) a (pointEntry os true s) events u
  result : PointMul.X86_64.Result (pointEntry os true s) u (PointMul.reference k generator)
  count : events.length ≤ PointMul.X86_64.instructionBound

theorem Path.value (h : Path os base a s k events u) :
    Coordinates (byteView u.mem) (s.regs.get .rsp + 616#64) (PointMul.reference k generator) :=
  mul_coordinates h.before.access.setup h.before.access.called h.result

theorem paired (h : Ready os base a s k) (g : Ready os base b t k₂) (eq : s.regs.get .rsp = t.regs.get .rsp) :
    ∃ u v events, Path os base a s k events u ∧ Path os base b t k₂ events v ∧
      (pointEvents os true s) ++ events = (pointEvents os true t) ++ events := by
  have same := public_inputs h.access.setup h.access.called g.access.setup g.access.called eq
  obtain ⟨key,left⟩ := mul_inputs h.access.setup h.access.called h.cells h.scalar
  obtain ⟨other,right⟩ := mul_inputs g.access.setup g.access.called g.cells g.scalar
  obtain ⟨u,v,events,first,second,ra,rb,bound⟩ :=
    PointMul.X86_64.execute_pair_bounded h.invoke g.invoke generator generator left right same
  rw [key] at ra
  rw [other] at rb
  exact ⟨u,v,events,⟨h,point_replay h.access,first,ra,bound⟩,⟨g,point_replay g.access,second,rb,bound⟩,
    by rw [point_public h.access g.access eq]⟩

end Crypto.Secp256k1.Sign.X86_64.Multiply
