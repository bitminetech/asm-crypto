import Proofs.KzgBlobToKzgCommitment.ARMEncoding
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.BlobToKzgCommitment.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}


open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Double (readPoint)
open private realize from Proofs.BlsG1Compress.ARMEqual

def encodeBound := 1087 + Crypto.BlsG1Affine.ARM64.instructionBound

structure Encoded (e : Encoding c u) (env : Environment rom base s size) (tick : Nat)
     (es : Trace) (v : State) : Prop where
  path : Crypto.BlsG1Compress.ARM64.Scheduled e.caller (e.context env tick) es v
  allowed : Allowed rom base s size es
  intact : Intact c v
  resume : Resume s u v
  pc : v.pc = u.readReg64 .lr
  bytes : (readWords v.mem (buffers s size).output.base).bytes =
    Crypto.BlsG1Compress.reference (readPoint u.mem (buffers s size).point.base)

namespace Encoding
variable (e : Encoding c u)

theorem emit (env : Environment rom base s size) (tick : Nat)

    {x : State} {es : Trace}
    (run : Crypto.ARM64.Linked.LinkedExecution (Crypto.BlsG1Compress.ARM64.imageAt (compressBase base)) (Crypto.BlsG1Compress.ARM64.clip e.caller).cpu es x)
    (serial : Crypto.BlsG1Compress.ARM64.SerialResult (compressBase base) (Crypto.BlsG1Compress.ARM64.clip e.caller).cpu x) :
    ∃ v, Encoded e env tick es v := by
  obtain ⟨out,sched,result,rights⟩ := realize e.caller (e.context env tick) run serial
  have intact : Intact c out := by
    apply e.intact
    intro p hit off
    apply Crypto.Kzg.ComputeCells.ARM64.linked_keeps sched.1 (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    exact fun i hi w => off ((rights i hi).2.1 p w)

  refine ⟨out,sched,fun i hi => e.route.widen (rights i hi),intact,
    ⟨result.abi.stack.trans e.call.stack,result.live,result.abi.threadPointer,result.abi.vectors,
      result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩,result.returns,?_⟩
  have bytes : (readWords out.mem (Crypto.BlsG1Compress.ARM64.output u).base).bytes =
      Crypto.BlsG1Compress.reference (Crypto.BlsG1Compress.ARM64.point u) := result.bytes
  have point : Crypto.BlsG1Compress.ARM64.point u = readPoint u.mem (buffers s size).point.base := by
    rw [← e.args.point]
    rfl
  rw [(compress_regions e.args).2,point] at bytes
  exact bytes

end Encoding
#print axioms Encoding.emit

end Crypto.Kzg.BlobToKzgCommitment.ARM64
