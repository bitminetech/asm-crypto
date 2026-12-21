import Proofs.KzgVerifyCellKzgProofBatch.X86PowerLoop

set_option autoImplicit false
set_option maxRecDepth 46000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
open Blocks (Context Installed)
open Crypto.Baseline (Address Region)
open Table (Prefix)
open Crypto.BlsMillerLoop (Stack Unchanged)
open Crypto.Kzg.VerifyCellKzgProofBatch.Powers (Progress cell shifted previous field)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open EthLib.Cryptography.Bls (Fr)
open X86
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

open Crypto.Kzg.FrMul.X86_64 (Invocation leftRegion rightRegion resultRegion stackRegion scratchRegion linkRegion)
open VerifyBlobKzgProofBatch.X86_64.WeightStage (MulAccess)
open VerifyBlobKzgProofBatch.X86_64.Multiply (Log Run out cost pair)
open VerifyBlobKzgProofBatch (power)
open Crypto.Kzg.BatchInverse (residue)
open Crypto.Kzg.FrInverse (encodeValue)

variable {u : Cpu} {c : Context} {l : Layout} {v : Input} {k : Stack} {p : Prefix} {x : Fr} {i : Nat} {s t : Cpu}

attribute [local irreducible] args tested launch result advance next seeded branch

def budget (n : Nat) := if n = 0 then 4 else 16 + length n

structure AccessPlan (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (s : Cpu) : Prop where
  start : Begin c l v (stack u) p x s
  seed : 0 < v.commitments.size → Permit c l v (branch s)
  supply : 0 < v.commitments.size → Supply c l v u p x (seeded (branch s))

inductive Execution (c : Context) (l : Layout) (v : Input) (u : Cpu) (p : Prefix)
    (x : Fr) (s : Cpu) : Log → Cpu → Prop where
  | empty {head} (start : Begin c l v (stack u) p x s) (zero : v.commitments.size = 0)
      (run : Path c s head (branch s)) (size : head.length = 4) :
      Execution c l v u p x s head (branch s)
  | full {head tail t} (start : Begin c l v (stack u) p x s) (pos : 0 < v.commitments.size)
      (grant : Permit c l v (branch s)) (run : Path c s head (seeded (branch s)))
      (size : head.length = 16) (loop : Loop c l v u p x (seeded (branch s)) tail t) :
      Execution c l v u p x s (head ++ tail) t

variable {log : Log}

theorem Execution.done (h : Execution c l v u p x s log t) : Done c l v (stack u) p x t := by
  cases h with
  | empty start zero => exact start.done zero
  | full _ _ _ _ _ loop => exact loop.done

theorem Execution.steps (h : Execution c l v u p x s log t) : log.length = budget v.commitments.size := by
  cases h with
  | empty _ zero _ size => rw [size,budget,if_pos zero]
  | full _ pos _ _ size loop => rw [List.length_append,size,loop.steps,budget,if_neg pos.ne']

theorem Execution.keep (h : Execution c l v u p x s log t) : Arrays.Keep s t := by
  cases h with
  | empty start => exact start.gate.effect.1
  | full start pos grant _ _ loop =>
    exact (start.gate.effect.1.trans (start.seed pos grant).effect.1).trans loop.keep

theorem Execution.outside (h : Execution c l v u p x s log t) (q : Address)
    (stackFree : ¬(stack u).full.Contains q) (free : ¬(Columns.area l v 5).Contains q) :
    (byteView t.mem).cells q = (byteView s.mem).cells q := by
  cases h with
  | empty start => rw [start.gate.effect.2.1]
  | full start pos grant _ _ loop =>
    have seed := start.seed pos grant
    refine (loop.outside q stackFree free).trans ((seed.outside q stackFree ?_).trans ?_)
    · exact fun bad => free ((Crypto.Kzg.VerifyCellKzgProofBatch.Powers.location seed.room pos).2.1 q bad)
    · rw [start.gate.effect.2.1]

theorem AccessPlan.paired {w : Cpu} (a : AccessPlan c l v u p x s)
    (b : AccessPlan c l v w p x t) (same : stack u = stack w) :
    ∃ log f z, Execution c l v u p x s log f ∧ Execution c l v w p x t log z := by
  have right := b.start
  rw [← same] at right
  by_cases zero : v.commitments.size = 0
  · obtain ⟨head,h,g,len,_⟩ := a.start.empty right zero
    exact ⟨_,_,_,.empty a.start zero h len,.empty b.start zero g len⟩
  have pos := Nat.pos_of_ne_zero zero
  obtain ⟨head,h,g,len,leftCursor,rightCursor⟩ := a.start.paired right pos (a.seed pos) (b.seed pos)
  rw [same] at rightCursor
  obtain ⟨tail,f,z,leftLoop,rightLoop,_⟩ :=
    (a.supply pos).paired (b.supply pos) same leftCursor rightCursor
  exact ⟨_,f,z,.full a.start pos (a.seed pos) h len leftLoop,
    .full b.start pos (b.seed pos) g len rightLoop⟩

#print axioms Execution.done
#print axioms Execution.steps
#print axioms Execution.keep
#print axioms Execution.outside
#print axioms AccessPlan.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Powers
