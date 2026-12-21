import Proofs.KzgVerifyCellKzgProofBatch.SearchOverwrite
import Proofs.KzgVerifyCellKzgProofBatch.X86SearchWalk

set_option autoImplicit false
set_option maxRecDepth 40000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search

open Blocks (Context Installed)
open EthLib.Cryptography.Kzg (KZGCommitment)
open X86
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.X86_64 (byteView)
open Block (out cursor row slot)

open Block (destination)
open SearchSlots (step step_step)

variable {c : Context} {s : Cpu} {keys : Array KZGCommitment} {key : KZGCommitment}
  {n : Nat} {m : Arm64.Memory}

theorem Misses.effect (h : Misses c keys key s n)
    (initial : (byteView s.mem) = SearchSlots.step m (s.regs.get .rsp) 0) :
    let u := seek s n
    Arrays.Keep s u ∧ (byteView u.mem) = SearchSlots.step m (s.regs.get .rsp) n ∧
    second u = second s ∧ destination u = destination s ∧ ∀ i, entry u i = entry s i := by
  induction n with
  | zero => exact ⟨by simp [Arrays.Keep,seek],initial,rfl,rfl,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨k,mem,q,d,a⟩ := ih (fun i lt => h i (by omega))
    have miss := h n (Nat.lt_succ_self n)
    obtain ⟨_,keep,w,r,_⟩ := miss.effect
    refine ⟨k.trans keep,?_,r.trans q,(miss.addresses n).2.trans d,fun i => (miss.addresses i).1.trans (a i)⟩
    rw [seek,w,k.1,mem,step_step]

def changes (m : Arm64.Memory) (s : Cpu) (keys : Array KZGCommitment) (key : KZGCommitment) :=
  let j := Lookup.position keys key
  let updated := SearchSlots.step m (s.regs.get .rsp) j
  let kept := if j = keys.size then
    (updated.write64 (entry s j) (second s)).write64 (s.regs.get .rsp + 88#64) (BitVec.ofNat 64 (j+1))
    else updated
  kept.write64 (destination s) (BitVec.ofNat 64 j)

theorem Walk.effect (h : Walk c keys key s)
    (initial : (byteView s.mem) = SearchSlots.step m (s.regs.get .rsp) 0) :
    let u := searched keys key s
    u.rip = c.base + 554#64 ∧ Arrays.Keep s u ∧
    (byteView u.mem) = changes m s keys key ∧ second u = second s := by
  obtain ⟨k,mem,q,d,a⟩ := h.before.effect initial
  obtain ⟨pc,keep,w,r⟩ := h.last.effect
  refine ⟨pc,k.trans keep,?_,r.trans q⟩
  simp only [searched,w,finalMemory,selectedMemory,insertion,changes,mem,k.1,q,d,a]

#print axioms Misses.effect
#print axioms Walk.effect
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Search
