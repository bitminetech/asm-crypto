import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMEntryData
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)
open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)

theorem capture_fixed (s : State)
    (first : s.mem.canRead (s.readReg64 .x0 + 16#64) 8 = true)
    (second : s.mem.canRead (s.readReg64 .x1 + 16#64) 8 = true) :
    FixedCPU s (runDecoded capture s) := by
  simp (config := {decide := true}) [State.readReg64,RegFile.read] at first second
  constructor <;> simp (config := {decide := true}) [capture,enterOps,runDecoded,execInstWithSvc,
    execLogicalShift,evalLogical,execAddSubShift,evalAddSub,addWithCarry64_add,shiftVal,shift64,
    execLdr,evalAddrMode,checkAddrSPAligned,checkRegSPAligned,AddrMode.baseReg,Memory.readSized,
    State.readReg,State.writeReg,State.readReg64,State.writeReg64,State.advancePC,
    RegFile.read,RegFile.write,BitVec.add_assoc,first,second]


structure BeforeWrite (s u : State) : Prop where
  stack : u.sp = s.sp - 96#64
  spillKept : Same (saved s).mem u.mem (spill s)
  outside : ∀ r, (Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64.stack s).Disjoint r → Same s.mem u.mem r
  status : u.status = s.status
  fixed : FixedCPU s u

variable {s u w : State} {b : Buffers} {q : Request} {fixed : Region → Prop}

theorem BeforeWrite.move (h : BeforeWrite s u) (k : Unchanged u w) : BeforeWrite s w := by
  refine ⟨k.stack.trans h.stack,?_,?_,k.status.trans h.status,h.fixed.trans k.fixed⟩
  · rw [k.memory]
    exact h.spillKept
  · rw [k.memory]
    exact h.outside

theorem BeforeWrite.finish (h : BeforeWrite s u) (a : EntryData s b q fixed) :
    FinishReady s u :=
  restore_saved a.spill_valid h.spillKept h.stack a.save a.read

theorem EntryData.opened (a : EntryData s b q fixed)
    (c : Captured (saved s) (runDecoded capture (saved s)))
    (k : GuardKept (runDecoded capture (saved s)) (afterGuard s)) :
    BeforeWrite s (afterGuard s) := by
  have args := a.arguments
  have fix := capture_fixed (saved s)
    (by rw [args.commitments];exact args.readM)
    (by rw [args.commitmentIndices];exact args.readN)
  have keep : FixedCPU s (saved s) := ⟨rfl,rfl,rfl,rfl⟩
  refine ⟨k.stack.trans c.stack,?_,?_,k.status.trans c.status,(keep.trans fix).trans k.fixed⟩
  · rw [k.memory,c.memory]
    exact fun _ _ => rfl
  · intro r away
    rw [k.memory,c.memory]
    exact saved_away a.spill_valid (a.spill_apart away)

#print axioms EntryData.opened
#print axioms BeforeWrite.finish
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
