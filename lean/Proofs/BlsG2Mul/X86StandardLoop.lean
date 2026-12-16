import Proofs.BlsG2Mul.X86StandardRoundTrace

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5100000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (byteView)
open EthLib.Cryptography.Bls (G1 G2)
variable [BlsG2Double.X86_64.FeatureProfile]

variable {base : Val} {c d : Invocation base} {s t u v : Cpu} {e f : Trace} {q r : G2}
  {n : Nat}

inductive Rounds (c : Invocation base) : Nat → Cpu → G2 → Trace → Prop
  | nil (s q) : Rounds c 0 s q []
  | step {s q t e f n} (hi : n < 256) (start : LoopState c s (n+1) q)
      (path : RoundPath c s t ⟨n,hi⟩ q e)
      (rest : Rounds c n t (round (inputScalar c.cpu) n (inputPoint c.cpu) q) f) :
      Rounds c (n+1) s q (e ++ f)

theorem Rounds.length (h : Rounds c n s q e) : e.length = n*roundSteps := by
  induction h with
  | nil => simp
  | step i _ path _ ih => rw [List.length_append,path.length,ih,Nat.succ_mul,Nat.add_comm]

theorem Rounds.events (a : Rounds c n s q e) (b : Rounds d n u r f) (same : Same c.cpu d.cpu) : e = f := by
  induction a generalizing u r f with
  | nil => cases b; rfl
  | step i start path _ ih =>
    cases b with
    | step j entry walk next =>
      exact congrArg₂ (· ++ ·) (path.events walk same start entry) (ih next)

structure LoopPath (c : Invocation base) (s t : Cpu) (n : Nat) (q : G2) (e : Trace) : Prop where
  path : Path c.cpu c.authority s e t
  exit : LoopState c t 0 (run (inputScalar c.cpu) (inputPoint c.cpu) n q)
  rounds : Rounds c n s q e

theorem loop_path (n : Nat) (bound : n ≤ 256) (start : LoopState c s n q) :
    ∃ t e, LoopPath c s t n q e := by
  induction n generalizing s q with
  | zero =>
    exact ⟨s,[],⟨.nil _,start,.nil _ _⟩⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n,by omega⟩
    obtain ⟨mid,e,first⟩ := round_path i start
    obtain ⟨out,f,rest⟩ := ih (by omega) first.exit
    exact ⟨out,e ++ f,⟨first.path.append rest.path,
      rest.exit,.step i.isLt start first rest.rounds⟩⟩

#print axioms Rounds.length
#print axioms Rounds.events
#print axioms loop_path
end Crypto.BlsG2Mul.Standard.X86_64
