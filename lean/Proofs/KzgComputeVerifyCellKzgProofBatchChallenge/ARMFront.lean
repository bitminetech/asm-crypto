import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)

variable {s u : State} {b : Buffers} {q : Request} {fixed : Region → Prop}

/-- The prefix ends at the first comparison or at a real machine return. -/
inductive Front (s : State) (b : Buffers) (q : Request) : State → Prop
  | returned {out : State} (result : EarlyResult s out b q) : Front s b q out
  | loop {v : State} (pc : Located s.pc .commitBound v)
      (head : AtHead v b q .commit 0) : Front s b q v

theorem Screen.front (a : EntryData s b q fixed) (opened : BeforeWrite s (afterGuard s))
    (path : Screen b q s u)
    (grants : b.Ready q → PlacementGrants u b) :
    ∃ xs out, Path s.pc s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨steps,route,bound,_⟩ := path.walk
  have length (last : Block) :
      (Walk.trace Block.trace (steps ++ [(last,u)])).length ≤ 160 := by
    apply Nat.le_trans (Walk.bounded Block.trace Block.trace_bound _)
    simp only [List.length_append,List.length_cons,List.length_nil]
    omega
  rcases path.outcome a opened with ⟨site,_,pc,result⟩ | ⟨v,pc,inputs,kept⟩
  · have leave : Path s.pc u [(.leave site,u)] (runDecoded site.code u) :=
      Walk.one (b := Block.leave site) pc
    exact ⟨_,_,route.append leave,length _,.returned result⟩
  · obtain ⟨placed,head⟩ := inputs.start v (grants v)
    have prepare : Path s.pc u [(.request,u)] (installed u) :=
      Walk.one (b := Block.request) pc
    have pos := placed.pc
    rw [pc,BitVec.add_assoc] at pos
    exact ⟨_,_,route.append prepare,length _,.loop pos head⟩

theorem EntryData.front (a : EntryData s b q fixed)
    (first : s.mem.canRead (b.cellIndices.region.base + 16#64) 8 = true)
    (second : s.mem.canRead (b.cells.region.base + 16#64) 8 = true)
    (third : s.mem.canRead (b.proofs.region.base + 16#64) 8 = true)
    (grants : b.Ready q → PlacementGrants s b) :
    ∃ xs out, Path s.pc s xs out ∧ (Walk.trace Block.trace xs).length ≤ 160 ∧ Front s b q out := by
  obtain ⟨opened,u,result⟩ := a.screened first second third
  apply result.front a opened
  intro ready
  have mem : u.mem = (afterGuard s).mem := by
    cases result with
    | small => rfl
    | mismatch _ _ _ _ keep _ _ => exact keep.memory
    | ready _ _ _ keep _ _ => exact keep.memory
  obtain ⟨c,k,_⟩ := entry_decision a.arguments a.regions.toValid a.save
  rw [k.memory,c.memory] at mem
  obtain ⟨r0,r1,r2,r3,r4,w0,w1,w2,w3,w4,w5,w6⟩ := grants ready
  constructor <;> rw [mem]
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r0
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r1
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r2
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r3
  · exact Crypto.HMACSHA256.ARM64.writeWords_canRead _ _ _ _ _ _ r4
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w0
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w1
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w2
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w3
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w4
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w5
  · exact (Crypto.HMACSHA256.ARM64.writeWords_canWrite s.mem (s.sp - 96#64)
      (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 _ 8).trans w6

#print axioms EntryData.front
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
