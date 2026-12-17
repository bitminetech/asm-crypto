import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Items
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Segment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : Cpu} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
variable {adx : Bool} {auth : Authority}
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {stk : Region} {k : Nat}
open Crypto.BlsG1Mul.Standard.X86_64 (parentTrace observes_eq)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte)

theorem inside_slot (ready : b.Ready q) (i : Fin q.m) (p : Address)
    (hit : (b.slot q.m i.val).Contains p) : b.scratch.Contains p :=
  (ready.inside (b.table q.m) (by simp)).2 _ ((ready.slot i).2 p hit)

def argumentsTrace (pc _sp : Address) (b : Buffers) (q : Request) (k : Nat) : Iteration → Trace
  | .commit =>
    [(pc,commitArgsOps[0],[]),
     (pc+4#64,commitArgsOps[1],[]),
     (pc+7#64,commitArgsOps[2],[⟨true,(b.slot q.m k).base,8⟩]),
     (pc+15#64,commitArgsOps[3],[])]
  | .proof =>
    [(pc,proofArgsOps[0],[]),
     (pc+4#64,proofArgsOps[1],[]),
     (pc+7#64,proofArgsOps[2],[])]
  | .cell =>
    [(pc,parseArgsOps[0],[]),
     (pc+7#64,parseArgsOps[1],[]),
     (pc+10#64,parseArgsOps[2],[]),
     (pc+14#64,parseArgsOps[3],[]),
     (pc+17#64,parseArgsOps[4],[])]

theorem args_observed (a : Compared u s b q j.phase k)
    : (itemBlock j.phase).trace s = j.argumentsTrace s.rip (s.regs.get .rsp) b q k := by
  have place := a.head.data.dest
  have live := a.head.data.live
  have cur := a.index
  cases j with
  | commit =>
    rw [phase,itemBlock,Block.trace,Block.code,commitArgs_bytes]
    simp only [commitArgsOps,parentTrace,observes_eq]
    rw [step_imulr .q .rdi (.reg .rax) (some 48#64) live (by decide) rfl]
    dsimp only
    rw [step_add_reg_reg _ .rdi .rbx (by exact live),
      step_mov_mem_reg _ _ _ (by exact live) rfl]
    have slot := b.indexed_slot q.m k
    rw [BitVec.add_assoc] at slot
    simp (config := {decide := true}) [argumentsTrace,commitArgsOps,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,Ea.addr,Ea.offset,Size.bytes,
      Scale.toVal,Regs.get_set_ne,BitVec.add_assoc,place,cur,slot]
  | proof =>
    rw [phase,itemBlock,Block.trace,Block.code,proofArgs_bytes]
    simp only [proofArgsOps,parentTrace,observes_eq]
    rw [step_imulr .q .rdi (.reg .rax) (some 48#64) live (by decide) rfl]
    dsimp only
    rw [step_add_reg_reg _ .rdi .r14 (by exact live)]
    simp (config := {decide := true}) [argumentsTrace,proofArgsOps,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,
      BitVec.add_assoc]
  | cell =>
    rw [phase,itemBlock,Block.trace,Block.code,parseArgs_bytes]
    simp only [parseArgsOps,parentTrace,observes_eq]
    rw [step_lea _ .rdx _ live rfl,step_mov_reg_reg _ _ _ (by exact live),
      step_shift_reg_nonzero .shl .q _ _ (by exact live) (by decide),
      step_add_reg_reg .q _ _ (by exact live)]
    simp (config := {decide := true}) [argumentsTrace,parseArgsOps,localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,fromReg,
      BitVec.add_assoc]

#print axioms args_observed
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
