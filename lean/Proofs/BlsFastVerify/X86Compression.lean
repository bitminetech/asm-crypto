import Proofs.BlsFastVerify.X86Entry
import Proofs.BlsFastVerify.Child
import Proofs.BlsG1Compress.X86Complete
import Proofs.BlsG1Compress.X86ADXComplete

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 3800000

namespace Crypto.BlsFastVerify.X86_64.Stages

open Crypto.Baseline (Address Region)
open Crypto.BlsMillerLoop (Stack Unchanged Within)
open Crypto.BlsHashToG2Point (Input Retained)
open EthLib.Cryptography.Bls.Signatures (DST)
open X86
open Crypto.X86_64 (byteView)

variable {l : Layout} {msg : Input l.hash l.msg} {dst : Input l.hash DST}
  {a b s t u w : Cpu} {base : Val} {k : Stack} {fast : Bool}

theorem Landing.pointEq (h : Landing l msg k fast base .compress s) :
    BlsG1Compress.X86_64.point s = BlsG1Double.readPoint (memory s) k.body := by
  have src : (BlsG1Compress.X86_64.input s).base = k.body := h.actual.1
  rw [BlsG1Compress.X86_64.point,src]
  simp only [memory,BlsFpMul.X86_64.readLimbs,BlsG1Double.readPoint,
    BlsFpNeg.ARM64.readWords,Crypto.X86_64.byteView_read64]
  rfl

theorem Landing.written (h : Landing l msg k fast base .compress s)
    (r : BlsG1Compress.X86_64.SerialResult s t) : Encoded k (memory s) (memory t) := by
  have out : (BlsG1Compress.X86_64.output s).base = (encoded k).base := h.actual.2
  have e := r.value
  rw [out,h.pointEq] at e
  have eq : BlsFpNeg.ARM64.readWords (memory t) (encoded k).base =
      BlsFpMul.X86_64.readLimbs t.mem (encoded k).base := by
    simp only [memory,BlsFpNeg.ARM64.readWords,BlsFpMul.X86_64.readLimbs,
      Crypto.X86_64.byteView_read64]
    rfl
  rw [Encoded,eq]
  exact e

theorem Landing.compression_frame (h : Landing l msg k fast base .compress s)
    (access : Retained (memory s) (memory t))
    (outside : ∀ p, ¬(BlsG1Compress.X86_64.frame s).Contains p → ¬(BlsG1Compress.X86_64.output s).Contains p →
      (memory t).cells p = (memory s).cells p) :
    Child k 1384 (encoded k) (memory s) (memory t) := by
  have dest : BlsG1Compress.X86_64.output s = encoded k :=
    congrArg (fun p => (⟨p,48⟩ : Region)) h.actual.2
  have area : BlsG1Compress.X86_64.frame s = HMACSHA256.stackRegion k.child 1384 := by
    rw [← h.sp]
    rfl
  refine ⟨access,?_⟩
  rw [← area,← dest]
  exact outside

theorem Landing.compressed (h : Landing l msg (stack a) fast base .compress s)
    (r : BlsG1Compress.X86_64.SerialResult s t) :
    Active l msg (stack a) t ∧ t.rip = base + BitVec.ofNat 64 CallSite.core.start ∧
      t.regs.get .r15 = (stack a).body := by
  refine ⟨⟨?_, (r.saved 0).trans h.key,
    (r.saved 1).trans h.message,
    (r.saved 2).trans h.signature,
    (r.saved 3).trans h.work,
    (r.saved 4).trans h.output,r.live⟩,
    r.returns.trans h.link,(r.saved 5).trans h.temp⟩
  have sp : t.regs.get .rsp = s.regs.get .rsp + 8#64 := r.stack
  rw [sp,h.sp,Stack.child,show (stack a).link = 8 by rfl]
  bv_omega

theorem Landing.pointEqADX (h : Landing l msg k fast base .compress s) :
    BlsG1Compress.X86_64.ADX.point s = BlsG1Double.readPoint (memory s) k.body := by
  have src : (BlsG1Compress.X86_64.ADX.input s).base = k.body := h.actual.1
  rw [BlsG1Compress.X86_64.ADX.point,src]
  simp only [memory,BlsFpMul.X86_64.readLimbs,BlsG1Double.readPoint,
    BlsFpNeg.ARM64.readWords,Crypto.X86_64.byteView_read64]
  rfl

theorem Landing.writtenADX (h : Landing l msg k fast base .compress s)
    (r : BlsG1Compress.X86_64.ADX.SerialResult s t) : Encoded k (memory s) (memory t) := by
  have out : (BlsG1Compress.X86_64.ADX.output s).base = (encoded k).base := h.actual.2
  have e := r.value
  rw [out,h.pointEqADX] at e
  have eq : BlsFpNeg.ARM64.readWords (memory t) (encoded k).base =
      BlsFpMul.X86_64.readLimbs t.mem (encoded k).base := by
    simp only [memory,BlsFpNeg.ARM64.readWords,BlsFpMul.X86_64.readLimbs,
      Crypto.X86_64.byteView_read64]
    rfl
  rw [Encoded,eq]
  exact e

theorem Landing.compressedADX (h : Landing l msg (stack a) fast base .compress s)
    (r : BlsG1Compress.X86_64.ADX.SerialResult s t) :
    Active l msg (stack a) t ∧ t.rip = base + BitVec.ofNat 64 CallSite.core.start ∧
      t.regs.get .r15 = (stack a).body := by
  refine ⟨⟨?_, (r.saved 0).trans h.key,
    (r.saved 1).trans h.message,
    (r.saved 2).trans h.signature,
    (r.saved 3).trans h.work,
    (r.saved 4).trans h.output,r.live⟩,
    r.returns.trans h.link,(r.saved 5).trans h.temp⟩
  have sp : t.regs.get .rsp = s.regs.get .rsp + 8#64 := r.stack
  rw [sp,h.sp,Stack.child,show (stack a).link = 8 by rfl]
  bv_omega

#print axioms Landing.pointEq
#print axioms Landing.written
#print axioms Landing.compression_frame
#print axioms Landing.compressed
#print axioms Landing.pointEqADX
#print axioms Landing.writtenADX
#print axioms Landing.compressedADX

end Crypto.BlsFastVerify.X86_64.Stages
