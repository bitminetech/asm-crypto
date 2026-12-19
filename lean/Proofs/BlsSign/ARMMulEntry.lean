import Proofs.BlsSign.ARMAdvance
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsSign.ARM64.Stages

open Crypto.Baseline
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsHashToG2Point (Input Retained)
open Arm64 (State)
open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)

variable {l : Layout} {msg : Input l.child l.msg} {dst : Input l.child EthLib.Cryptography.Bls.Signatures.DST}
  {base : Address} {a b s t : Arm64.State} {fast : Bool}


open Crypto.BlsHashToG2Point (savedAt)
open Crypto.Kzg.FrFromDigest (digestAt)
open Crypto.BlsSkToPk (accepted accepted_status)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.BlsSkToPk.ARM64 (secretOut)
open Crypto.BlsXmd.ARM64 (Same)

def mulBase (base : Address) := base + BitVec.ofInt 64 CallSite.mul.delta

structure MulArgs (l : Layout) (base : Address) (a s : State) : Prop where
  pc : s.pc = mulBase base
  link : s.readReg64 .lr = base + 132#64
  input : BlsG2Mul.ARM64.point s = l.temp
  scalar : BlsG2Mul.ARM64.scalar s = savedAt (a.sp) 128
  output : BlsG2Mul.ARM64.output s = l.product
  stack : s.sp = savedAt (a.sp) 128
  live : s.status = .Running

structure ReadyMul (l : Layout) (base : Address) (a s : State) : Prop where
  args : MulArgs l base a s
  factors : Factors l (inputKey l a) (savedAt (a.sp) 128) s.mem
  effect : Hashed l (a.sp) 3136 a.mem s.mem

theorem ReadyMul.view (h : ReadyMul l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem MulArgs.same (x : MulArgs l base a s) (y : MulArgs l base b t)
    (stack : a.sp = b.sp) : BlsG2Mul.ARM64.Same s t :=
  ⟨x.stack.trans (by rw [stack];exact y.stack.symm),x.input.trans y.input.symm,
    x.scalar.trans (by rw [stack];exact y.scalar.symm),x.output.trans y.output.symm,x.link.trans y.link.symm⟩

theorem Advance.ready (x : Advance l base fast a s) (_room : Space l (a.sp) 3136)
    (_fits : l.fits) (e : Entered .mul base s t) :
    ReadyMul l base a t ∧ Same s.mem t.mem (stackRegion (a.sp) 128) := by
  have args : MulArgs l base a t :=
    ⟨e.pc,e.link,e.first.trans x.slot,e.second.trans x.exit.stack,
      e.third.trans (congrArg (· + 288) x.slot),e.stack.trans x.exit.stack,e.live.trans x.exit.live⟩
  refine ⟨⟨args,?_,?_⟩,?_⟩
  · rw [e.memory];exact x.factors
  · rw [e.memory];exact x.effect
  · rw [e.memory];exact fun _ _ => rfl

#print axioms ReadyMul.view
#print axioms MulArgs.same
#print axioms Advance.ready

end Crypto.BlsSign.ARM64.Stages
