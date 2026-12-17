import Proofs.KzgComputeKzgProof.ARMPair
import Proofs.KzgComputeKzgProof.ARMDecodeEnv
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeKzgProof.ARM64

variable {rom : Crypto.Baseline.Region → Prop}

open Arm64 (State)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

open Crypto.ARM64.Imported (runDecoded CPUProjection)
open Crypto.Poly1305.ARM64 (run_append)

variable {base : Word} {s u v : State} {size : Nat}
    {c : Invocation rom base s size}


structure DecodeRun (e : Decoding c u) (env : Environment rom base s size) (tick : Nat)
     (es : Trace) (v : State) : Prop where
  run : Crypto.Kzg.FrFromBytes.ARM64.PointRun e.caller (e.context env tick) es v
  allowed : Allowed rom base s size es
  idle : Idle c v
  resume : Resume s u v
  pc : v.pc = u.readReg64 .lr
  keeps : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.FrFromBytes.ARM64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p

theorem decode_adapt (e : Decoding c u) (env : Environment rom base s size) (tick : Nat)
    {es : Trace}
    (run : Crypto.Kzg.FrFromBytes.ARM64.PointRun e.caller (e.context env tick) es v) :
    DecodeRun e env tick es v := by
  have result := run.result
  have path := run.path
  have rights := run.allowed
  have keep : ∀ p, (scope rom base s size).protected p → ¬(Crypto.Kzg.FrFromBytes.ARM64.scope (decodeBase base) u).exclusive p → v.mem.cells p = u.mem.cells p := by
    intro p hit off
    apply Crypto.Kzg.ComputeCells.ARM64.linked_keeps path (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    exact fun i hi w => off ((rights i hi).2.1 p w)
  have idle : Idle c v := by
    have same (p : Address) (hit : (scope rom base s size).protected p) : v.mem.perm p = u.mem.perm p :=
      Crypto.Kzg.ComputeCells.ARM64.linked_permissions path (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit)
    refine ⟨e.intact keep,?_,?_⟩
    · intro p hit
      exact Crypto.Kzg.ComputeCells.ARM64.linked_readable path (Crypto.Kzg.ComputeCells.ARM64.nested_holds env tick e.route hit) (e.call.read p hit)
    · intro p hit
      simpa only [Arm64.Memory.canWrite,Arm64.Memory.allPerm,same p (.inr hit)] using e.call.write p hit
  refine ⟨run,fun i hi => e.route.widen (rights i hi),idle,?_,result.returns,keep⟩
  exact ⟨result.abi.stack.trans e.call.stack,result.running,result.abi.threadPointer,result.abi.vectors,
    result.abi.fpsr,congrFun result.abi.nonvolatile 0⟩

#print axioms decode_adapt

end Crypto.Kzg.ComputeKzgProof.ARM64
