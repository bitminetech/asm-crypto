import Proofs.KzgComputeBlobKzgProof.ARMEncoding
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.ARM64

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
  idle : Idle c v
  y : v.readReg64 .x24 = u.readReg64 .x24
  offset : v.readReg64 .x26 = u.readReg64 .x26
  value : ∀ p, (buffers s size).value.Contains p → v.mem.cells p = u.mem.cells p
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
  have keep (p : Address) (hit : (scope rom base s size).protected p)
      (off : ¬(Crypto.BlsG1Compress.ARM64.scope (compressBase base) u).exclusive p) :
      out.mem.cells p = u.mem.cells p := by
    apply Crypto.Kzg.ComputeCells.ARM64.linked_keeps sched.1 (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    exact fun i hi w => off ((rights i hi).2.1 p w)
  have sameValue (p : Address) (hit : (buffers s size).value.Contains p) :
      out.mem.cells p = u.mem.cells p := by
    have owned := e.call.ready.value_inside p hit
    apply keep p (.inr (.inr (.inl owned)))
    rintro (out | stk)
    · rw [(compress_regions e.args).2] at out
      exact e.call.ready.outputScratch p ⟨out,owned⟩
    · exact c.mapping.stackStorage p ⟨compress_inside e.call p stk,owned⟩
  have intact := e.intact keep
  have idle : Idle c out := by
    have same (p : Address) (hit : (scope rom base s size).protected p) : out.mem.perm p = u.mem.perm p :=
      Crypto.Kzg.ComputeCells.ARM64.linked_permissions sched.1
        (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    refine ⟨intact,?_,?_⟩
    · intro p hit
      exact Crypto.Kzg.ComputeCells.ARM64.linked_readable sched.1
        (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit) (e.call.read p hit)
    · intro p hit
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same p (.inr hit)] using e.call.write p hit
  refine ⟨out,sched,fun i hi => e.route.widen (rights i hi),intact,
    idle,congrFun result.abi.nonvolatile 6,congrFun result.abi.nonvolatile 8,sameValue,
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

end Crypto.Kzg.ComputeBlobKzgProof.ARM64
