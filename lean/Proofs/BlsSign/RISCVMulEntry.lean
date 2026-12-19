import Proofs.BlsSign.RISCVAdvance
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.RISCV64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants savedOffset reservedStack)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : CPU} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.BlsSkToPk.RISCV64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)

def mulBase (base : Address) := base + BitVec.ofInt 64 CallSite.mul.delta

structure MulArgs (l : Layout) (base : Address) (a s : CPU) : Prop where
  pc : s.pc = mulBase base
  link : s.reg 1#5 = base + 100#64
  input : BlsG2Mul.Standard.RISCV64.point s = l.temp
  scalar : BlsG2Mul.Standard.RISCV64.scalarPtr s = savedAt (a.reg 2) 144
  output : BlsG2Mul.Standard.RISCV64.output s = l.product
  stack : s.reg 2 = savedAt (a.reg 2) 144

structure ReadyMul (l : Layout) (base : Address) (a s : CPU) : Prop where
  args : MulArgs l base a s
  factors : Factors l (inputKey l a) (savedAt (a.reg 2) 144) s.mem
  effect : Hashed l (a.reg 2) 3232 a.mem s.mem

theorem ReadyMul.view (h : ReadyMul l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem MulArgs.same (x : MulArgs l base a s) (y : MulArgs l base b t)
    (stack : a.reg 2 = b.reg 2) : BlsG2Mul.Standard.RISCV64.Same s t :=
  ⟨x.pc.trans y.pc.symm,x.stack.trans (by rw [stack];exact y.stack.symm),x.input.trans y.input.symm,
    x.scalar.trans (by rw [stack];exact y.scalar.symm),x.output.trans y.output.symm,x.link.trans y.link.symm⟩

theorem Advance.ready (x : Advance l base a s) (_room : Space l (a.reg 2) 3232)
    (_fits : l.fits) (e : Entered .mul base s t) :
    ReadyMul l base a t ∧ Same s.mem t.mem (stackRegion (a.reg 2) 144) := by
  have args : MulArgs l base a t :=
    ⟨e.pc,e.link,e.first.trans x.slot,e.second.trans x.exit.stack,
      e.third.trans (congrArg (· + 288) x.slot),e.stack.trans x.exit.stack⟩
  refine ⟨⟨args,?_,?_⟩,?_⟩
  · rw [e.memory];exact x.factors
  · rw [e.memory];exact x.effect
  · rw [e.memory];exact fun _ _ => rfl

#print axioms ReadyMul.view
#print axioms MulArgs.same
#print axioms Advance.ready

end Crypto.BlsSign.RISCV64.Stages
