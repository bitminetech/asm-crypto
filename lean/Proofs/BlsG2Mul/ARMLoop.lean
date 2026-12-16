import Proofs.BlsG2Mul.ARMRoundTrace

set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 14000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open EthLib.Cryptography.Bls (G2)

variable {base : Word} {c d : Invocation base} {s t u v : State} {e f : Trace} {q r : G2}
  {n : Nat}

inductive Rounds (c : Invocation base) : Nat → State → G2 → Trace → Prop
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

structure LoopPath (c : Invocation base) (s t : State) (n : Nat) (q : G2) (e : Trace) : Prop where
  path : LinkedExecution base s e t
  platform : Platform s t
  exit : LoopState c t 0 (run (inputScalar c.cpu) (inputPoint c.cpu) n q)
  rounds : Rounds c n s q e

theorem loop_path (n : Nat) (bound : n ≤ 256) (start : LoopState c s n q) :
    ∃ t e, LoopPath c s t n q e := by
  induction n generalizing s q with
  | zero =>
    exact ⟨s,[],⟨.nil _ start.live,Crypto.AES128CTR.ARM64.RegisterFrame.refl _ _,start,.nil _ _⟩⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n,by omega⟩
    obtain ⟨mid,e,first⟩ := round_path i start
    obtain ⟨out,f,rest⟩ := ih (by omega) first.exit
    exact ⟨out,e ++ f,⟨first.path.append rest.path,first.platform.trans rest.platform,
      rest.exit,.step i.isLt start first rest.rounds⟩⟩

#print axioms Rounds.length
#print axioms Rounds.events
#print axioms loop_path
end Crypto.BlsG2Mul.ARM64
