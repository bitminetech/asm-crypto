import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVLengthRoute
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVReturnPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVMetadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Kzg.FrInverse.RISCV64 (framed)

def afterGuard (s : CPU) := run (enter ++ capacity) s

variable {s u : CPU} {b : Buffers} {q : Request}

theorem entry_decision (a : Arguments (framed 0 s) b q) (v : b.Valid q) :
    Captured (framed 0 s) (run capture (framed 0 s)) ∧
    GuardKept (run capture (framed 0 s)) (afterGuard s) ∧
    BlockInputs (afterGuard s) b q ∧
    (afterGuard s).pc = s.pc + if b.scratch.bytes < required q then 422#64 else 72#64 := by
  have pc : (framed 0 s).pc = s.pc + 28#64 := rfl
  obtain ⟨c,k,p,done⟩ := a.test v
  rw [afterGuard,entry_run s]
  refine ⟨c,k,p,?_⟩
  rw [pc,BitVec.add_assoc] at done
  unfold tested at done
  rw [done]
  split <;> rfl

inductive Screen (b : Buffers) (q : Request) (s : CPU) : CPU → Prop
  | small (low : b.scratch.bytes < required q)
      (branch : (afterGuard s).pc = s.pc + 422#64)
      (result : reference b.scratch.bytes q = (1,none)) :
      Screen b q s (afterGuard s)
  | mismatch {u : CPU} (space : required q ≤ b.scratch.bytes) (different : ¬Lengths q)
      (start : (afterGuard s).pc = s.pc + 72#64)
      (route : LengthRoute s.pc (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.pc = s.pc + 454#64)
      (result : reference b.scratch.bytes q = (15,none)) : Screen b q s u
  | ready {u : CPU} (ok : b.Ready q)
      (start : (afterGuard s).pc = s.pc + 72#64)
      (route : LengthRoute s.pc (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.pc = s.pc + 98#64)
      (inputs : LengthInputs u b q) : Screen b q s u

theorem screen (v : b.Valid q) (p : BlockInputs (afterGuard s) b q)
    (pc : (afterGuard s).pc = s.pc + if b.scratch.bytes < required q then 422#64 else 72#64) :
    ∃ u, Screen b q s u := by
  by_cases small : b.scratch.bytes < required q
  · rw [if_pos small] at pc
    exact ⟨_,.small small pc (by rw [reference,if_pos small])⟩
  · rw [if_neg small] at pc
    obtain ⟨u,path,inputs,kept,dest⟩ := p.route v pc
    have space := Nat.le_of_not_lt small
    by_cases good : Lengths q
    · rw [if_pos good] at dest
      exact ⟨u,.ready ⟨v,space,good⟩ pc path kept dest inputs⟩
    · rw [if_neg good] at dest
      exact ⟨u,.mismatch space good pc path kept dest (by rw [reference,if_neg small,if_pos good])⟩

#print axioms entry_decision
#print axioms screen
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
