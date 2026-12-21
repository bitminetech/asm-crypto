import Proofs.KzgVerifyCellKzgProofBatch.SearchOverwrite
import Proofs.KzgVerifyCellKzgProofBatch.ARMSearchWalk

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search

open Blocks (Context Installed Path)
open EthLib.Cryptography.Kzg (KZGCommitment)
open Arm64 Crypto.ARM64.Imported
open Crypto.Poly1305.ARM64 (run_append)
open Block (out cursor row slot)

open Block (destination)
open SearchSlots (step step_step)

variable {c : Context} {s : State} {keys : Array KZGCommitment} {key : KZGCommitment}
  {n : Nat} {m : Arm64.Memory}

theorem Misses.effect (h : Misses c keys key s n)
    (initial : s.mem = SearchSlots.step m (s.sp) 0) :
    let u := seek s n
    Arrays.Keep s u ∧ u.mem = SearchSlots.step m (s.sp) n ∧
    second u = second s ∧ destination u = destination s ∧ ∀ i, entry u i = entry s i := by
  induction n with
  | zero => exact ⟨by simp [Arrays.Keep,seek],initial,rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨k,mem,q,d,a⟩ := ih (fun i lt => h i (by omega))
    have miss := h n (Nat.lt_succ_self n)
    obtain ⟨_,keep,w,r,_⟩ := miss.effect
    refine ⟨k.trans keep,?_,r.trans q,(miss.addresses n).2.trans d,fun i => (miss.addresses i).1.trans (a i)⟩
    rw [seek,w,k.1,mem,step_step]

def changes (m : Arm64.Memory) (s : State) (keys : Array KZGCommitment) (key : KZGCommitment) :=
  let j := Lookup.position keys key
  let updated := SearchSlots.step m (s.sp) j
  let kept := if j = keys.size then
    (updated.write64 (entry s j) (second s)).write64 (s.sp + 88#64) (BitVec.ofNat 64 (j+1))
    else updated
  kept.write64 (destination s) (BitVec.ofNat 64 j)

theorem Walk.effect (h : Walk c keys key s)
    (initial : s.mem = SearchSlots.step m (s.sp) 0) :
    let u := searched keys key s
    u.pc = c.base + 500#64 ∧ Arrays.Keep s u ∧
    u.mem = changes m s keys key ∧ second u = second s := by
  obtain ⟨k,mem,q,d,a⟩ := h.before.effect initial
  obtain ⟨pc,keep,w,r⟩ := h.last.effect
  refine ⟨pc,k.trans keep,?_,r.trans q⟩
  simp only [searched,w,finalMemory,selectedMemory,insertion,changes,mem,k.1,q,d,a]

#print axioms Misses.effect
#print axioms Walk.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Search
