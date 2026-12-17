import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86LengthRoute
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ReturnPath
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Metadata
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)


def afterGuard (s : Cpu) := execute (enter ++ capacity) s

variable {s u : Cpu} {b : Buffers} {q : Request}

theorem entry_decision (a : Arguments (framed s) b q) (v : b.Valid q)
    (live : s.ms = none) (target : canonical (s.rip + 505#64) = true) :
    Captured (framed s) (execute capture (framed s)) ∧
    GuardKept (execute capture (framed s)) (afterGuard s) ∧
    BlockInputs (afterGuard s) b q ∧
    (afterGuard s).rip = s.rip + if b.scratch.bytes < required q then 505#64 else 74#64 := by
  have pc : (framed s).rip = s.rip + 14#64 := framed_pc s
  obtain ⟨c,k,p,done⟩ := a.test v (by rw [pc,BitVec.add_assoc];exact target)
  rw [afterGuard,entry_run s live]
  refine ⟨c,k,p,?_⟩
  rw [pc,BitVec.add_assoc] at done
  unfold tested at done
  rw [done]
  split <;> rfl

inductive Screen (b : Buffers) (q : Request) (s : Cpu) : Cpu → Prop
  | small (low : b.scratch.bytes < required q)
      (branch : (afterGuard s).rip = s.rip + 505#64)
      (result : reference b.scratch.bytes q = (1,none)) :
      Screen b q s (afterGuard s)
  | mismatch {u : Cpu} (space : required q ≤ b.scratch.bytes) (different : ¬Lengths q)
      (start : (afterGuard s).rip = s.rip + 74#64)
      (route : LengthRoute s.rip (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.rip = s.rip + 525#64)
      (result : reference b.scratch.bytes q = (15,none)) : Screen b q s u
  | ready {u : Cpu} (ok : b.Ready q)
      (start : (afterGuard s).rip = s.rip + 74#64)
      (route : LengthRoute s.rip (afterGuard s) u)
      (kept : Unchanged (afterGuard s) u)
      (branch : u.rip = s.rip + 114#64)
      (inputs : LengthInputs u b q) : Screen b q s u

theorem screen (v : b.Valid q) (p : BlockInputs (afterGuard s) b q)
    (pc : (afterGuard s).rip = s.rip + if b.scratch.bytes < required q then 505#64 else 74#64)
    (target : canonical (s.rip + 525#64) = true) :
    ∃ u, Screen b q s u := by
  by_cases small : b.scratch.bytes < required q
  · rw [if_pos small] at pc
    exact ⟨_,.small small pc (by rw [reference,if_pos small])⟩
  · rw [if_neg small] at pc
    obtain ⟨u,path,inputs,kept,dest⟩ := p.route v pc target
    have space := Nat.le_of_not_lt small
    by_cases good : Lengths q
    · rw [if_pos good] at dest
      exact ⟨u,.ready ⟨v,space,good⟩ pc path kept dest inputs⟩
    · rw [if_neg good] at dest
      exact ⟨u,.mismatch space good pc path kept dest (by rw [reference,if_neg small,if_pos good])⟩

#print axioms entry_decision
#print axioms screen
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
