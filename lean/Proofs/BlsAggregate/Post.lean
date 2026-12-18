import Proofs.BlsAggregate.Accumulator
import Proofs.BlsG2Compress.OutputMemory

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000
namespace Crypto.BlsAggregate

open Arm64 (Memory)
open Crypto.Baseline (Region)
open Crypto.BlsG2Compress (outputBytes)
open EthLib.Cryptography.Bls (G1 G2 BLSSignature BlsError)
open EthLib.Cryptography.Bls.Signatures (pointToSignature)

/-- Serial result on the caller memory, including untouched output on failure. -/
structure Post (f : Stack) (out : Region) (ks : Signatures) (m t : Memory) : Prop where
  value : ∀ sig, reference ks = .ok sig → outputBytes t out.base = sig
  failure : status ks ≠ 0#64 → ∀ p, out.Contains p → t.cells p = m.cells p
  frame : ∀ p, ¬f.area.Contains p → ¬out.Contains p → t.cells p = m.cells p

structure BeforeRestore (f : Stack) (out : Region) (ks : Signatures) (m saved t : Memory) (code : BitVec 64) : Prop where
  statusEq : code = status ks
  post : Post f out ks m t
  savedEq : ∀ p, f.savedArea.Contains p → t.cells p = saved.cells p

variable {f : Stack} {out one : Region} {m s t : Memory} {h : Header}
  {k : BLSSignature} {tail : Signatures} {ks : Signatures}

theorem failed (v : Placement f h out one) (save : Saved f m s) (stable : Preserves f s t)
    {err : BlsError} (bad : reference ks = .error err) :
    BeforeRestore f out ks m s t (status ks) := by
  have untouched (p) (away : ¬f.area.Contains p) :=
    (stable.outside v.good p away).trans (save.outside v.good p away)
  refine ⟨rfl,⟨?_,?_,fun p off _ => untouched p off⟩,stable.saved v.good⟩
  · intro sig eq
    rw [bad] at eq
    contradiction
  · intro _ p hit
    exact untouched p (fun off => v.outStack p ⟨hit,off⟩)

theorem empty_post (v : Placement f h out one) (save : Saved f m s) :
    BeforeRestore f out [] m s s 9#64 :=
  failed v save (Preserves.refl f s) reference_nil

theorem rejected_post (v : Placement f h out one) (save : Saved f m s) (stable : Preserves f s t)
    {err : BlsError} (bad : loop G1.zero (k::tail) = .error err) :
    BeforeRestore f out (k::tail) m s t 8#64 := by
  have code : status (k::tail) = 8#64 := by rw [status_cons,bad];rfl
  rw [← code]
  exact failed v save stable (err := err) (by rw [reference_cons,bad];rfl)

theorem encoded_post (v : Placement f h out one) (save : Saved f m s)
    {p : G2} (ok : loop G1.zero (k::tail) = .ok p) (bytes : outputBytes t out.base = pointToSignature p)
    (stable : ∀ x, ¬f.callee.Contains x → ¬f.workspace.Contains x → ¬out.Contains x →
      t.cells x = s.cells x) :
    BeforeRestore f out (k::tail) m s t 0#64 := by
  have code : status (k::tail) = 0#64 := by rw [status_cons,ok];rfl
  have g := v.good
  refine ⟨code.symm,⟨?_,fun ne => (ne code).elim,?_⟩,?_⟩
  · intro sig eq
    rw [reference_cons,ok] at eq
    change (Except.ok (pointToSignature p) : Result) = Except.ok sig at eq
    exact bytes.trans (Except.ok.inj eq)
  · intro x away off
    exact (stable x (fun hit => away (g.inside 0 f.child (by unfold Stack.bytes;omega) x hit))
      (fun hit => away (g.inside _ _ g.workspace_fits x hit)) off).trans (save.outside g x away)
  · intro x hit
    have := g.fits
    have apart : f.callee.Disjoint f.savedArea :=
      g.separate _ _ _ _ (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)
    exact stable x (fun c => apart x ⟨c,hit⟩) (fun w => g.workspace_saved x ⟨w,hit⟩)
      (fun a => v.outStack x ⟨a,g.inside (f.bytes - f.saved) f.saved (by unfold Stack.bytes;omega) x hit⟩)

#print axioms failed
#print axioms empty_post
#print axioms rejected_post
#print axioms encoded_post

end Crypto.BlsAggregate
