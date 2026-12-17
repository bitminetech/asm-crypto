import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItems
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {stk : Region} {k : Nat}
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem inside_slot (ready : b.Ready q) (i : Fin q.m) (p : Address)
    (hit : (b.slot q.m i.val).Contains p) : b.scratch.Contains p :=
  (ready.inside (b.table q.m) (by simp)).2 _ ((ready.slot i).2 p hit)

def argumentsTrace (pc sp : Address) (b : Buffers) (q : Request) (k : Nat) : Iteration → Trace
  | .commit =>
    [⟨pc,pc+4#64,sp,sp,[]⟩,
     ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
     ⟨pc+8#64,pc+12#64,sp,sp,[]⟩,
     ⟨pc+12#64,pc+16#64,sp,sp,[⟨true,(b.slot q.m k).base,8⟩]⟩,
     ⟨pc+16#64,pc+20#64,sp,sp,[]⟩]
  | .proof =>
    [⟨pc,pc+4#64,sp,sp,[]⟩,
     ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
     ⟨pc+8#64,pc+12#64,sp,sp,[]⟩]
  | .cell =>
    [⟨pc,pc+4#64,sp,sp,[]⟩,
     ⟨pc+4#64,pc+8#64,sp,sp,[]⟩,
     ⟨pc+8#64,pc+12#64,sp,sp,[]⟩]

theorem args_observed (a : Compared u s b q j.phase k) (lt : k < j.phase.count q)
    (write : ∀ p, b.scratch.Contains p → s.mem.canWrite p 1 = true)
    : (itemBlock j.phase).trace s = j.argumentsTrace s.pc (s.sp) b q k := by
  have place := a.head.data.dest
  have cur : s.readReg64 .x28 = BitVec.ofNat 64 k := by cases j <;> exact a.head.position
  cases j with
  | commit =>
    rw [phase,itemBlock,Block.trace,Block.code,commitArgs_bytes]
    have grant := a.head.data.ready.slot_writable ⟨k,lt⟩ s.mem write
    have slot := b.slot_base q.m k
    rw [BitVec.add_assoc] at slot
    simp (config := {decide := true}) [State.readReg64,RegFile.read] at place cur
    simp (config := {decide := true}) [argumentsTrace,commitArgsOps,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,execAddSubImm,evalAddSub,addWithCarry64_add,
      execDataProc3,execMoveWide,State.readReg,State.writeReg,State.readReg64,State.writeReg64,
      State.advancePC,RegFile.read,RegFile.write,BitVec.add_assoc,place,cur,slot,execStr,extendVal,
      evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,MemWidth.bytes,
      Memory.writeSized,State.setMem,grant]
  | proof =>
    rw [phase,itemBlock,Block.trace,Block.code,proofArgs_bytes]
    simp (config := {decide := true}) [argumentsTrace,proofArgsOps,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,State.advancePC,BitVec.add_assoc,
      execAddSubImm,execDataProc3,execMoveWide,State.writeReg,State.writeReg64,
      evalAddSub,addWithCarry64_add,State.readReg,State.readReg64,RegFile.read,RegFile.write]
  | cell =>
    rw [phase,itemBlock,Block.trace,Block.code,parseArgs_bytes]
    simp (config := {decide := true}) [argumentsTrace,parseArgsOps,decodedEvents,
      instructionObservation,dataAccesses,execInstWithSvc,State.advancePC,BitVec.add_assoc,
      execAddSubImm,execAddSubShift,State.writeReg,State.writeReg64,
      evalAddSub,addWithCarry64_add,State.readReg,State.readReg64,RegFile.read,RegFile.write,shiftVal,shift64]

#print axioms args_observed
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
