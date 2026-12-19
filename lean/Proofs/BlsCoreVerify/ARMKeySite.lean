import Proofs.BlsKeyValidatePoint.ARMSerial
import Proofs.BlsCoreVerify.ARMKeyDecision
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.ARM64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : State} {base : Address} {k : Stack}

open Crypto.ARM64.Imported (InstructionObservation)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsHashToG2Point.ARM64.Stages (retained_write_all)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : State}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.ARM64 (inputBytes)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes)

def keyBase (base : Address) := base + BitVec.ofInt 64 arm64ValidateDelta

theorem Arrived.key_bytes (p : Entry l msg dst base a) (h : Arrived l msg base a s .validate) :
    inputBytes s = publicKey l (memory a) := by
  refine Eq.trans ?_ (key_preserved p.inputs.space (p.effect.trans h.trail.toEffect))
  rw [inputBytes,read_word_bytes]
  change BlsG1Uncompress.ARM64.readMemoryBytes (memory s) (s.readReg64 .x0) = _
  rw [h.landing.actual.1]
  rfl

theorem key_public (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Arrived l msg base a s .validate) (y : Arrived l msg base b t .validate)
    (same : a.sp = b.sp) (key : publicKey l (memory a) = publicKey l (memory b)) :
    Crypto.BlsKeyValidatePoint.ARM64.SamePublic s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.landing.sp.trans ((congrArg Stack.child eq).trans y.landing.sp.symm),
    x.landing.actual.1.trans y.landing.actual.1.symm,x.landing.actual.2.trans y.landing.actual.2.symm,
    x.landing.link.trans y.landing.link.symm,(x.key_bytes p).trans (key.trans (y.key_bytes q).symm)⟩

open Crypto.BlsKeyValidatePoint.ARM64 (ParserResources SubgroupStatic SerialResources outputPoint)

structure KeySite (addr : Address) (s : State) : Prop where
  code : (BlsKeyValidatePoint.ARM64.imageAt addr .wrapper).CodeLoaded s.mem
  parser : ParserResources addr s
  subgroup : SubgroupStatic addr s
  outputWrite : ∀ p, (outputPoint s).Contains p → s.mem.canWrite p 1 = true

theorem Arrived.key_call (p : Entry l msg dst base a) (h : Arrived l msg base a s .validate)
    (r : KeySite (keyBase base) s) : SerialResources (keyBase base) s := by
  have v := p.inputs.space
  have out : outputPoint s = stagedKey l := by rw [outputPoint,h.landing.actual.2];rfl
  refine ⟨h.landing.pc,h.landing.live,r.code,r.parser,r.subgroup,?_,?_,r.outputWrite⟩
  · rw [out]
    exact v.layout.staged
  · rw [out,BlsKeyValidatePoint.ARM64.stack,h.landing.sp]
    exact Crypto.BlsMillerLoop.flip (v.outside (depth := 2640) (by change 2640 ≤ 3856;decide) v.layout.staged_in)

#print axioms Arrived.key_bytes
#print axioms key_public
#print axioms Arrived.key_call

end Crypto.BlsCoreVerify.ARM64.Stages
