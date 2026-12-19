import Proofs.BlsFastVerify.ARMEntry
import Proofs.BlsFastVerify.Child
import Proofs.BlsG1Compress.ARMComplete

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.ARM64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Arm64 (State)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : State} {base : Address} {k : Stack}

theorem Landing.pointEq (h : Landing l msg k base .compress s) :
    BlsG1Compress.ARM64.point s = BlsG1Double.readPoint (memory s) k.body := by
  have src : (BlsG1Compress.ARM64.input s).base = k.body := h.actual.1
  rw [BlsG1Compress.ARM64.point,src]
  rfl

theorem Landing.written {dest : Address} (h : Landing l msg k base .compress s)
    (r : BlsG1Compress.ARM64.SerialResult dest s t) : Encoded k (memory s) (memory t) := by
  have out : (BlsG1Compress.ARM64.output s).base = (encoded k).base := h.actual.2
  have e := r.value
  rw [out,h.pointEq] at e
  exact e

theorem Landing.compression_frame (h : Landing l msg k base .compress s)
    (access : Retained (memory s) (memory t))
    (outside : ∀ p, ¬(BlsG1Compress.ARM64.frame s).Contains p → ¬(BlsG1Compress.ARM64.output s).Contains p →
      (memory t).cells p = (memory s).cells p) :
    Child k 1488 (encoded k) (memory s) (memory t) := by
  have dest : BlsG1Compress.ARM64.output s = encoded k :=
    congrArg (fun p => (⟨p,48⟩ : Region)) h.actual.2
  have area : BlsG1Compress.ARM64.frame s = HMACSHA256.stackRegion k.child 1488 := by
    rw [← h.sp]
    rfl
  refine ⟨access,?_⟩
  rw [← area,← dest]
  exact outside

theorem Landing.compressed {dest : Address} (h : Landing l msg (stack a) base .compress s)
    (r : BlsG1Compress.ARM64.SerialResult dest s t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 CallSite.core.start ∧
      t.readReg64 .x24 = (stack a).body := by
  refine ⟨⟨?_, (congrFun r.abi.nonvolatile 1).trans h.key,
    (congrFun r.abi.nonvolatile 2).trans h.message,
    (congrFun r.abi.nonvolatile 3).trans h.signature,
    (congrFun r.abi.nonvolatile 4).trans h.work,
    (congrFun r.abi.nonvolatile 5).trans h.output,r.live⟩,
    r.returns.trans h.link,(congrFun r.abi.nonvolatile 6).trans h.temp⟩
  rw [r.abi.stack,h.sp,Stack.child,show (stack a).link = 0 by rfl]
  simp

#print axioms Landing.pointEq
#print axioms Landing.written
#print axioms Landing.compression_frame
#print axioms Landing.compressed

end Crypto.BlsFastVerify.ARM64.Stages
