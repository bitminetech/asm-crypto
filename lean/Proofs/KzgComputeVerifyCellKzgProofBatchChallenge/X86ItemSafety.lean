import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemEvents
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

open Crypto.Baseline (CallAccess)

theorem args_grants (ctx : IndexMark.Context base b stk fixed u)
    (a : Compared u s b q j.phase k) (lt : k < j.phase.count q) :
    Grants ctx.auth (itemBlock j.phase).code s := by
  cases j with
  | commit =>
    rw [phase,itemBlock,Block.code,commitArgs_bytes]
    let i : Fin q.m := ⟨k,lt⟩
    have ready := a.head.data.ready
    have place := a.head.data.dest
    have cur := a.index
    have live := a.head.data.live
    have slot := b.indexed_slot q.m k
    rw [BitVec.add_assoc] at slot
    have grant : ∀ p, DataByte ⟨true,(b.slot q.m k).base,8⟩ p →
        canonical p = true ∧ ctx.auth.writable p := by
      rintro p ⟨j,lt,rfl⟩
      exact ctx.rights.write _ (.inr (.inl (inside_slot ready i _
        (caller_region_contains_offset _ (ready.slot i).1 j lt))))
    simp only [commitArgsOps,Grants]
    rw [step_imulr .q .rdi (.reg .rax) (some 48#64) live (by decide) rfl]
    dsimp only
    rw [step_add_reg_reg _ .rdi .rbx (by exact live)]
    simp (config := {decide := true}) [localAccesses,Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,Ea.addr,Ea.offset,Size.bytes,
      Scale.toVal,Regs.get_set_ne,BitVec.add_assoc,place,cur,slot]
    exact grant
  | proof =>
    rw [phase,itemBlock,Block.code,proofArgs_bytes]
    simp (config := {decide := true}) [Grants,proofArgsOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]
  | cell =>
    rw [phase,itemBlock,Block.code,parseArgs_bytes]
    simp (config := {decide := true}) [Grants,parseArgsOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

#print axioms args_grants
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
