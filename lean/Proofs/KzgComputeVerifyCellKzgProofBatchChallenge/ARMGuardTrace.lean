import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMCompleted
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

open Crypto.HMACSHA256.ARM64 (save_code_events saveCode enter_code)

namespace GuardTrace

private theorem join (l h : List Instr) (s : State) :
    decodedEvents (l ++ h) s = decodedEvents l s ++ decodedEvents h (runDecoded l s) := by
  induction l generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [List.cons_append,decodedEvents,ih,runDecoded]

private theorem tail_same (a : Arguments s b q) (c : Arguments u b q)
    (pos : s.pc = u.pc) (level : s.sp = u.sp)
    (dst : (runDecoded (capture ++ (enter.drop 17 ++ capacity)) s).pc = (runDecoded (capture ++ (enter.drop 17 ++ capacity)) u).pc)
    (sp1 : (runDecoded (capture ++ (enter.drop 17 ++ capacity)) s).sp = s.sp)
    (sp2 : (runDecoded (capture ++ (enter.drop 17 ++ capacity)) u).sp = u.sp)
    : decodedEvents (capture ++ (enter.drop 17 ++ capacity)) s = decodedEvents (capture ++ (enter.drop 17 ++ capacity)) u := by
  rw [enter_bytes,capacity_bytes] at dst sp1 sp2 ⊢

  have m := a.commitments
  have n := a.commitmentIndices
  have space := a.dest
  have m' := c.commitments
  have n' := c.commitmentIndices
  have space' := c.dest
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at m n space m' n' space'
  simp only [capture,enterOps,capacityOps,List.drop_succ_cons,List.drop_zero,List.take_succ_cons,
    List.take_zero,List.cons_append,List.nil_append,decodedEvents,instructionObservation,runDecoded]
      at dst sp1 sp2 ⊢
  rw [sp1,sp2,dst]
  simp (config := {decide := true}) [dataAccesses,execInstWithSvc,execLogicalShift,
      evalLogical,execAddSubImm,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
      execBitfield,evalBitfield,execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,
      AddrMode.baseReg,MemWidth.bytes,Memory.readSized,State.readReg,State.writeReg,
      State.readReg64,State.writeReg64,State.advancePC,RegFile.read,RegFile.write,
      State.setPState,BitVec.add_assoc,
      m,n,space,m',n',space',a.readM,a.readN,a.readSpace,c.readM,c.readN,c.readSpace,pos,level]

theorem trace_same (a : EntryData s b q fixed) (c : EntryData u b q fixed)
    (pos : s.pc = u.pc) (level : s.sp = u.sp) :
    Block.entry.trace s = Block.entry.trace u := by
  rw [Block.trace,Block.trace,Block.code,entry_split,join _ _ s,join _ _ u]
  refine congrArg₂ (· ++ ·) ?_ ?_

  · rw [save_code_events _ 96 a.save.aligned a.save.saveAligned a.save.writes,
      save_code_events _ 96 c.save.aligned c.save.saveAligned c.save.writes,pos,level]
  · rw [enter_code _ 96 a.save.aligned a.save.saveAligned a.save.writes,
      enter_code _ 96 c.save.aligned c.save.saveAligned c.save.writes]
    refine tail_same a.arguments c.arguments (congrArg (· + 28#64) pos)
      (congrArg (· - 96#64) level) ?_ ?_ ?_
    all_goals
      simp only [Crypto.Poly1305.ARM64.run_append]
    · obtain ⟨_,_,_,ad⟩ := entry_decision a.arguments a.regions.toValid a.save
      obtain ⟨_,_,_,cd⟩ := entry_decision c.arguments c.regions.toValid c.save
      rw [afterGuard,entry_run _ a.save] at ad
      rw [afterGuard,entry_run _ c.save] at cd
      exact ad.trans ((congrArg (· + _) pos).trans cd.symm)
    · obtain ⟨cap,keep,_⟩ := entry_decision a.arguments a.regions.toValid a.save
      have h := keep.stack.trans cap.stack
      rw [afterGuard,entry_run _ a.save] at h
      exact h
    · obtain ⟨cap,keep,_⟩ := entry_decision c.arguments c.regions.toValid c.save
      have h := keep.stack.trans cap.stack
      rw [afterGuard,entry_run _ c.save] at h
      exact h

#print axioms trace_same
end GuardTrace
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
