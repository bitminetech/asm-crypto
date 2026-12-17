import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMGuardRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)
open Crypto.HMACSHA256.ARM64 (decodedEvents restore_code_events savedRegister)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}

namespace Counts

theorem effectA (a : BlockInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthA s) (h : AccessRights b stk fixed s) :
    LengthInputs (Block.lengthA.eval s) b q ∧ Unchanged s (Block.lengthA.eval s) ∧
      (Block.lengthA.eval s).pc = base + if q.cellIndices.size = q.n then 104#64 else 496#64 := by
  change s.pc = base + 88#64 at pos

  obtain ⟨initial,pre,start⟩ := a.begin_lengths
  rw [pos,BitVec.add_assoc] at start
  rw [Block.eval,Block.code,← firstSize_eq]
  have read := h.header v.cellIndices (by simp [Buffers.shared]) 16 (by decide)
  obtain ⟨inputs,keep,step⟩ := initial.stepA v (by rw [pre.memory];exact read)
  refine ⟨inputs,pre.trans keep,?_⟩
  rw [start,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameA (a : BlockInputs s b q) (c : BlockInputs u b q)
    (pos : s.pc = u.pc) (level : s.sp = u.sp)
    (read : s.mem.canRead (b.cellIndices.region.base + 16#64) 8 = true)
    (read' : u.mem.canRead (b.cellIndices.region.base + 16#64) 8 = true)
    (dst : (Block.lengthA.eval s).pc = (Block.lengthA.eval u).pc)
    (sp1 : (Block.lengthA.eval s).sp = s.sp)
    (sp2 : (Block.lengthA.eval u).sp = u.sp) :
    Block.lengthA.trace s = Block.lengthA.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeA_bytes,matchA_bytes]
  have m := a.cellIndices
  have n := c.cellIndices
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at m n
  simp only [Block.eval,Block.code,sizeA_bytes,matchA_bytes,sizeAOps,matchAOps,
    List.cons_append,List.nil_append,decodedEvents,instructionObservation,runDecoded] at dst sp1 sp2 ⊢
  rw [sp1,sp2,dst]
  simp (config := {decide := true}) [dataAccesses,execInstWithSvc,
      execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
      execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
      State.setPState,BitVec.add_assoc,
      m,n,read,read',pos,level]

#print axioms effectA
#print axioms sameA

theorem effectB (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthB s) (h : AccessRights b stk fixed s) :
    LengthInputs (Block.lengthB.eval s) b q ∧ Unchanged s (Block.lengthB.eval s) ∧
      (Block.lengthB.eval s).pc = base + if q.cells.size = q.n then 116#64 else 496#64 := by
  change s.pc = base + 104#64 at pos
  have read := h.header v.cells (by simp [Buffers.shared]) 16 (by decide)
  obtain ⟨inputs,keep,step⟩ := a.stepB v read
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameB (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) (level : s.sp = u.sp)
    (read : s.mem.canRead (b.cells.region.base + 16#64) 8 = true)
    (read' : u.mem.canRead (b.cells.region.base + 16#64) 8 = true)
    (dst : (Block.lengthB.eval s).pc = (Block.lengthB.eval u).pc)
    (sp1 : (Block.lengthB.eval s).sp = s.sp)
    (sp2 : (Block.lengthB.eval u).sp = u.sp) :
    Block.lengthB.trace s = Block.lengthB.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeB_bytes,matchB_bytes]
  have m := a.cells
  have n := c.cells
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at m n
  simp only [Block.eval,Block.code,sizeB_bytes,matchB_bytes,sizeBOps,matchBOps,
    List.cons_append,List.nil_append,decodedEvents,instructionObservation,runDecoded] at dst sp1 sp2 ⊢
  rw [sp1,sp2,dst]
  simp (config := {decide := true}) [dataAccesses,execInstWithSvc,
      execAddSubShift,evalAddSub,shiftVal,shift64,
      execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
      State.setPState,BitVec.add_assoc,
      m,n,read,read',pos,level]

#print axioms effectB
#print axioms sameB

theorem effectC (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthC s) (h : AccessRights b stk fixed s) :
    LengthInputs (Block.lengthC.eval s) b q ∧ Unchanged s (Block.lengthC.eval s) ∧
      (Block.lengthC.eval s).pc = base + if q.proofs.size = q.n then 128#64 else 496#64 := by
  change s.pc = base + 116#64 at pos
  have read := h.header v.proofs (by simp [Buffers.shared]) 16 (by decide)
  obtain ⟨inputs,keep,step⟩ := a.stepC v read
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameC (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.pc = u.pc) (level : s.sp = u.sp)
    (read : s.mem.canRead (b.proofs.region.base + 16#64) 8 = true)
    (read' : u.mem.canRead (b.proofs.region.base + 16#64) 8 = true)
    (dst : (Block.lengthC.eval s).pc = (Block.lengthC.eval u).pc)
    (sp1 : (Block.lengthC.eval s).sp = s.sp)
    (sp2 : (Block.lengthC.eval u).sp = u.sp) :
    Block.lengthC.trace s = Block.lengthC.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeC_bytes,matchC_bytes]
  have m := a.proofs
  have n := c.proofs
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at m n
  simp only [Block.eval,Block.code,sizeC_bytes,matchC_bytes,sizeCOps,matchCOps,
    List.cons_append,List.nil_append,decodedEvents,instructionObservation,runDecoded] at dst sp1 sp2 ⊢
  rw [sp1,sp2,dst]
  simp (config := {decide := true}) [dataAccesses,execInstWithSvc,
      execAddSubShift,evalAddSub,shiftVal,shift64,
      execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
      State.setPState,BitVec.add_assoc,
      m,n,read,read',pos,level]

#print axioms effectC
#print axioms sameC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
