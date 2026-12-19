import Proofs.BlsSign.ARMMulPair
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

def compressBase (base : Address) := base + BitVec.ofInt 64 CallSite.compress.delta

structure EncArgs (l : Layout) (base : Address) (a s : State) : Prop where
  pc : s.pc = compressBase base
  link : s.readReg64 .lr = base + 144#64
  input : s.readReg64 .x0 = l.product
  output : s.readReg64 .x1 = l.output
  stack : s.sp = savedAt (a.sp) 128
  live : s.status = .Running

structure ReadyEnc (l : Layout) (base : Address) (a s : State) : Prop where
  args : EncArgs l base a s
  product : Product l (inputKey l a) s.mem
  effect : Hashed l (a.sp) 3136 a.mem s.mem

theorem ReadyEnc.view (h : ReadyEnc l base a s) : View l a s :=
  ⟨h.effect.access,fun p z _ k => h.effect.frame p z k⟩

theorem Multiplied.ready (x : Multiplied l base fast a s) (_room : Space l (a.sp) 3136)
    (_fits : l.fits) (e : Entered .compress base s t) :
    ReadyEnc l base a t ∧ Same s.mem t.mem (stackRegion (a.sp) 128) := by
  have args : EncArgs l base a t :=
    ⟨e.pc,e.link,e.first.trans (congrArg (· + 288) x.slot),e.second.trans x.output,
      e.stack.trans x.exit.stack,e.live.trans x.exit.live⟩
  refine ⟨⟨args,?_,?_⟩,?_⟩
  · rw [e.memory];exact x.product
  · rw [e.memory];exact x.effect
  · rw [e.memory];exact fun _ _ => rfl

#print axioms ReadyEnc.view
#print axioms Multiplied.ready

end Crypto.BlsSign.ARM64.Stages
