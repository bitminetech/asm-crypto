import Proofs.BlsKeyValidatePoint.RISCVSerial
import Proofs.BlsCoreVerify.RISCVKeyDecision
set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3200000

namespace Crypto.BlsCoreVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.BlsCoreVerify.RISCV64.Wrapper (updated writeDest writeNext writeOffset writtenValue)
open Crypto.RISCV64 (CPU Addr)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)

variable {l : Layout} {msg : Input l.hash l.msg} {a s t : CPU} {base : Addr} {k : Stack}

open Crypto.RISCV64 (Access)
open Crypto.Poly1305.RISCV64 (CodeGrants reservedStack savedOffset)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.BlsHashToG2Point.RISCV64.Stages (retained_access)
open Crypto.BlsCoreVerify.Image
open EthLib.Cryptography.Bls.Signatures (DST)

variable {dst : Input l.hash DST} {b : CPU}

open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsG1Uncompress.RISCV64 (callerBytes)

def keyBase (base : Addr) := base + BitVec.ofInt 64 riscvValidateDelta

theorem Arrived.key_bytes (p : Entry l msg dst base a) (h : Arrived l msg base a s .validate) :
    callerBytes s = publicKey l (memory a) := by
  refine Eq.trans ?_ (key_preserved p.inputs.space (p.effect.trans h.trail.toEffect))
  change BlsG1Uncompress.ARM64.readMemoryBytes (memory s) (s.reg 10#5) = _
  rw [h.landing.actual.1]
  rfl

theorem key_public (p : Entry l msg dst base a) (q : Entry l msg dst base b)
    (x : Arrived l msg base a s .validate) (y : Arrived l msg base b t .validate)
    (same : a.reg 2#5 = b.reg 2#5) (key : publicKey l (memory a) = publicKey l (memory b)) :
    Crypto.BlsG1Uncompress.RISCV64.SamePublic s t := by
  have eq : stack a = stack b := by simp only [stack,same]
  exact ⟨x.landing.sp.trans ((congrArg Stack.child eq).trans y.landing.sp.symm),
    x.landing.actual.1.trans y.landing.actual.1.symm,x.landing.actual.2.trans y.landing.actual.2.symm,
    x.landing.link.trans y.landing.link.symm,(x.key_bytes p).trans (key.trans (y.key_bytes q).symm)⟩

#print axioms Arrived.key_bytes
#print axioms key_public

end Crypto.BlsCoreVerify.RISCV64.Stages
