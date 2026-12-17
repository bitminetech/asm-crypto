import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Admission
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
abbrev Record := Trace

variable {stk : Region}
inductive Invoked (base : Address) (adx : Bool) (auth : Authority) (space : Allocation b q stk fixed)
    (env : Crypto.X86_64.Environment (ownership b stk fixed)) (tick : Nat) (u : Cpu) :
    (j : Iteration) → Fin (j.size q) → Record → Cpu → Prop where
  | commit {k : Fin q.m} {es : Record} {w : Cpu}
      (h : PointEntry b q (.commitment k) stk fixed (CallSite.validate.target base) adx auth u)
      (actual : PointEntry.Run h space env tick es w) :
      Invoked base adx auth space env tick u .commit k es w
  | proof {k : Fin q.proofs.size} {es : Record} {w : Cpu}
      (h : PointEntry b q (.proof k) stk fixed (CallSite.proof.target base) adx auth u)
      (actual : PointEntry.Run h space env tick es w) :
      Invoked base adx auth space env tick u .proof k es w
  | cell {k : Fin q.cells.size} {es : Trace} {w : Cpu}
      (h : ParseEntry b q k stk fixed (CallSite.parse.target base) auth u)
      (actual : ParseEntry.Run h space env tick es w) :
      Invoked base adx auth space env tick u .cell k es w

def limit (adx : Bool) := Crypto.KzgValidateG1.X86_64.instructionBound adx + 512 * 64 + 22

variable {env : Crypto.X86_64.Environment (ownership b stk fixed)} {tick : Nat} {es : Record}

theorem Invoked.bounds {space : Allocation b q stk fixed}
    (actual : Invoked base adx auth space env tick u j i es w) :
    es.length ≤ limit adx ∧ Allowed (ownership b stk fixed) es := by
  cases actual with
  | commit h a | proof h a =>
    exact ⟨le_trans a.bound (by unfold limit;omega),PointEntry.allowed h space env tick a⟩
  | cell h a =>
    refine ⟨?_,a.allowed⟩
    unfold limit
    have := a.bound
    omega

theorem Invoked.response (a : EntryData s b q fixed) (l : Launch s v u j.site.call base)
    {env : Crypto.X86_64.Environment (ownership b (stack s) fixed)}
    (actual : Invoked base adx auth a.regions env tick u j i es w) :
    Response base b q j i v w := by
  cases actual with
  | commit h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.point_return a h run
    exact ⟨link,ok,abi,mem,fun _ => rfl⟩
  | proof h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.point_return a h run
    exact ⟨link,ok,abi,mem,fun _ => rfl⟩
  | cell h run =>
    obtain ⟨link,ok,abi,mem⟩ := l.parse_return a h run
    refine ⟨link,ok,abi,mem,?_⟩
    change statusWord w ≠ 0 → statusWord w = 10
    have status := run.status
    change statusWord w = BlobToPoly.status _ at status
    rw [status,BlobToPoly.status]
    split <;> simp

#print axioms Invoked.bounds
#print axioms Invoked.response
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
