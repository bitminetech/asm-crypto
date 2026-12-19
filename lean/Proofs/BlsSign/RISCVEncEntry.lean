import Proofs.BlsSign.RISCVMulPair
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

def compressBase (base : Address) := base + BitVec.ofInt 64 CallSite.compress.delta

structure EncArgs (l : Layout) (base : Address) (a s : CPU) : Prop where
  pc : s.pc = compressBase base
  link : s.reg 1#5 = base + 110#64
  input : s.reg 10#5 = l.product
  output : s.reg 11#5 = l.output
  stack : s.reg 2 = savedAt (a.reg 2) 144

structure ReadyEnc (l : Layout) (base : Address) (a s : CPU) : Prop where
  args : EncArgs l base a s
  product : Product l (inputKey l a) s.mem
  effect : Hashed l (a.reg 2) 3232 a.mem s.mem

theorem ReadyEnc.view (h : ReadyEnc l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Multiplied.ready (x : Multiplied l base a s) (_room : Space l (a.reg 2) 3232)
    (_fits : l.fits) (e : Entered .compress base s t) :
    ReadyEnc l base a t ∧ Same s.mem t.mem (stackRegion (a.reg 2) 144) := by
  have args : EncArgs l base a t :=
    ⟨e.pc,e.link,e.first.trans (congrArg (· + 288) x.slot),e.second.trans x.output,
      e.stack.trans x.exit.stack⟩
  refine ⟨⟨args,?_,?_⟩,?_⟩
  · rw [e.memory];exact x.product
  · rw [e.memory];exact x.effect
  · rw [e.memory];exact fun _ _ => rfl

#print axioms ReadyEnc.view
#print axioms Multiplied.ready

end Crypto.BlsSign.RISCV64.Stages
