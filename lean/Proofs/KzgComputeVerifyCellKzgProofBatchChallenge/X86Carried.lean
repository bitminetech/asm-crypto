import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Segment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86ItemPair
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Kzg.ComputeChallenge.X86_64 (nested_holds)
open Crypto.Kzg.ComputeCells.X86_64 (linked_keeps)
open Crypto.Kzg.FrPow.X86_64 (same_cell_of_read)

structure Carried (b : Buffers) (stk : Region) (fixed : Region → Prop)
    (s u : Cpu) : Prop where
  shared : ∀ p, (ownership b stk fixed).shared p → (byteView u.mem).cells p = (byteView s.mem).cells p

variable {s u v : Cpu} {b : Buffers} {q : Request} {stk : Region} {fixed : Region → Prop}
  {base : Address} {tick : Nat} {es : Trace}

theorem Carried.trans (h : Carried b stk fixed s u) (d : Carried b stk fixed u v) :
    Carried b stk fixed s v :=
  ⟨fun p hit => (d.shared p hit).trans (h.shared p hit)⟩

theorem IndexMark.Context.carried (ctx : IndexMark.Context base b stk fixed s)
    (space : Allocation b q stk fixed) (path : ctx.Segment tick es u)
    (allowed : Allowed (ownership b stk fixed) es) : Carried b stk fixed s u := by
  constructor
  intro p hit
  apply same_cell_of_read
  apply linked_keeps path (fun k z => ctx.env.keeps k z p (.inl hit))
  exact fun e he write => space.apart p hit ((allowed e he).2.1 p write)

namespace Iteration
variable {space : Allocation b q stk fixed} {env : Crypto.X86_64.Environment (ownership b stk fixed)}
    {j : Iteration} {i : Fin (j.size q)} {xs : Record}
variable {auth : Authority} {adx : Bool}

theorem Invoked.carried (run : Invoked base adx auth space env tick s j i xs u) :
    Carried b stk fixed s u := by
  cases run with
  | commit h r | proof h r =>
    constructor
    · intro p hit
      apply same_cell_of_read
      apply PointEntry.keeps h space env tick r p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)
  | cell h r =>
    constructor
    · intro p hit
      apply same_cell_of_read
      apply r.keeps p (.inl hit)
      exact fun bad => space.apart p hit (h.grants.exclusive _ bad)

#print axioms Invoked.carried
end Iteration
#print axioms IndexMark.Context.carried
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
