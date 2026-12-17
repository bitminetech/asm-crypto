import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86GuardRun
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)
open Crypto.X86_64 (platformState byteView_write64)

open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.Kzg.FrInverse.X86_64 (return_public return_grants)
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.X86_64 (savedReg)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

variable {x y z t : Point} {site : ReturnSite}
open Crypto.Poly1305.X86_64 (localAccesses)

namespace Counts

theorem effectA (a : BlockInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthA s) (valid : BranchTargets base) :
    LengthInputs (Block.lengthA.eval s) b q ∧ Unchanged s (Block.lengthA.eval s) ∧
      (Block.lengthA.eval s).rip = base + if q.cellIndices.size = q.n then 94#64 else 525#64 := by
  change s.rip = base + 74#64 at pos

  obtain ⟨initial,pre,start⟩ := a.begin_lengths
  rw [pos,BitVec.add_assoc] at start
  rw [Block.eval,Block.code,← firstSize_eq]
  have target : canonical (base + 525#64) = true := valid (.leave .mismatch)
  obtain ⟨inputs,keep,step⟩ := initial.stepA v (by rw [start,BitVec.add_assoc];exact target)
  refine ⟨inputs,pre.trans keep,?_⟩
  rw [start,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameA (a : BlockInputs s b q) (c : BlockInputs u b q)
    (pos : s.rip = u.rip) (level : s.regs.get .rsp = u.regs.get .rsp) :
    Block.lengthA.trace s = Block.lengthA.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeA_bytes,matchA_bytes]
  simp (config := {decide := true}) [parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,BitVec.add_assoc,Cpu.setReg,Cpu.writeOperand,
      Value.writeView_q,Regs.get_set_ne,Regs.get_set_same,
      a.live,c.live,
      sizeAOps,matchAOps,a.cellIndices,c.cellIndices,pos,level]

#print axioms effectA
#print axioms sameA

theorem effectB (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthB s) (valid : BranchTargets base) :
    LengthInputs (Block.lengthB.eval s) b q ∧ Unchanged s (Block.lengthB.eval s) ∧
      (Block.lengthB.eval s).rip = base + if q.cells.size = q.n then 104#64 else 525#64 := by
  change s.rip = base + 94#64 at pos
  have target : canonical (base + 525#64) = true := valid (.leave .mismatch)
  obtain ⟨inputs,keep,step⟩ := a.stepB v (by rw [pos,BitVec.add_assoc];exact target)
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameB (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.rip = u.rip) :
    Block.lengthB.trace s = Block.lengthB.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeB_bytes,matchB_bytes]
  simp (config := {decide := true}) [parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,
      a.live,c.live,
      sizeBOps,matchBOps,a.cells,c.cells,pos]

#print axioms effectB
#print axioms sameB

theorem effectC (a : LengthInputs s b q) (v : b.Valid q)
    (pos : Located base .lengthC s) (valid : BranchTargets base) :
    LengthInputs (Block.lengthC.eval s) b q ∧ Unchanged s (Block.lengthC.eval s) ∧
      (Block.lengthC.eval s).rip = base + if q.proofs.size = q.n then 114#64 else 525#64 := by
  change s.rip = base + 104#64 at pos
  have target : canonical (base + 525#64) = true := valid (.leave .mismatch)
  obtain ⟨inputs,keep,step⟩ := a.stepC v (by rw [pos,BitVec.add_assoc];exact target)
  refine ⟨inputs,keep,?_⟩
  rw [pos,BitVec.add_assoc] at step
  split <;> rename_i cond
  · rw [if_pos cond] at step
    exact step
  · rw [if_neg cond] at step
    exact step

theorem sameC (a : LengthInputs s b q) (c : LengthInputs u b q)
    (pos : s.rip = u.rip) :
    Block.lengthC.trace s = Block.lengthC.trace u := by
  rw [Block.trace,Block.trace,Block.code,sizeC_bytes,matchC_bytes]
  simp (config := {decide := true}) [parentTrace,observes_eq,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,step,Cpu.stopped,
      Cpu.readOperand,Cpu.getReg,Ea.addr,Ea.offset,Value.trunc_q,Cpu.setFlags,Cpu.setRip,
      Cpu.readMem,Size.bytes,
      a.live,c.live,
      sizeCOps,matchCOps,a.proofs,c.proofs,pos]

#print axioms effectC
#print axioms sameC
end Counts
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
