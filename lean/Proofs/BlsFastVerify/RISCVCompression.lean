import Proofs.BlsFastVerify.RISCVEntry
import Proofs.BlsFastVerify.Child
import Proofs.BlsG1Compress.RISCVSerialTail

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.RISCV64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.RISCV64 (CPU Addr)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : CPU} {base : Addr} {k : Stack}

variable {call : BlsG1Compress.RISCV64.Invocation base}

theorem Landing.pointEq (h : Landing l msg k base .compress s) :
    BlsG1Compress.RISCV64.point s = BlsG1Double.readPoint (memory s) k.body := by
  have src : (BlsG1Compress.RISCV64.input s).base = k.body := h.actual.1
  rw [BlsG1Compress.RISCV64.point,src]
  rfl

theorem Landing.written {dest : Addr} {call : BlsG1Compress.RISCV64.Invocation dest} (h : Landing l msg k base .compress call.cpu)
    (r : BlsG1Compress.RISCV64.Result call t) : Encoded k (memory call.cpu) (memory t) := by
  have out : (BlsG1Compress.RISCV64.output call.cpu).base = (encoded k).base := h.actual.2
  have e := r.bytes
  rw [out,h.pointEq] at e
  exact e

theorem Landing.compression_frame (h : Landing l msg k base .compress s)
    (access : Retained (memory s) (memory t))
    (outside : ∀ p, ¬(BlsG1Compress.RISCV64.frame s).Contains p → ¬(BlsG1Compress.RISCV64.output s).Contains p →
      (memory t).cells p = (memory s).cells p) :
    Child k 1600 (encoded k) (memory s) (memory t) := by
  have dest : BlsG1Compress.RISCV64.output s = encoded k :=
    congrArg (fun p => (⟨p,48⟩ : Region)) h.actual.2
  have area : BlsG1Compress.RISCV64.frame s = HMACSHA256.stackRegion k.child 1600 := by
    rw [← h.sp]
    rfl
  refine ⟨access,?_⟩
  rw [← area,← dest]
  exact outside

theorem Landing.compressed {dest : Addr} {call : BlsG1Compress.RISCV64.Invocation dest} (h : Landing l msg (stack a) base .compress call.cpu)
    (r : BlsG1Compress.RISCV64.Result call t) :
    Active l msg (stack a) t ∧ t.pc = base + BitVec.ofNat 64 CallSite.core.start ∧
      t.reg 22#5 = (stack a).body + 192#64 := by
  refine ⟨⟨?_, (r.saved 2).trans h.key,
    (r.saved 3).trans h.message,
    (r.saved 4).trans h.signature,
    (r.saved 5).trans h.work,
    (r.saved 6).trans h.output⟩,
    r.pc.trans h.link,(r.saved 7).trans h.temp⟩
  rw [r.stack,h.sp,Stack.child,show (stack a).link = 0 by rfl]
  simp

#print axioms Landing.pointEq
#print axioms Landing.written
#print axioms Landing.compression_frame
#print axioms Landing.compressed

end Crypto.BlsFastVerify.RISCV64.Stages
