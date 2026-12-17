import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMItemEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMSegment
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)

namespace Iteration
variable {s t v u w z : State} {b : Buffers} {q : Request} {base : Address}
    {fixed : Region → Prop} {j : Iteration} {i : Fin (j.size q)}
open Crypto.ARM64.Imported (caller_region_contains_offset)
variable {stk : Region} {k : Nat}
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Crypto.Baseline (CallAccess)

theorem slot_store (ready : b.Ready q) (i : Fin q.m) (next sp : Address)
    (rom : ∀ n < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n)) :
    CallAccess (ownership b stk fixed) (observedAccessEvent
      ⟨base + 212#64,next,sp,sp,[⟨true,(b.slot q.m i.val).base,8⟩]⟩) := by
  refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro p (fetch|⟨a,ha,read,_⟩)
    · exact (IndexMark.straight rom 212 (by decide) next sp).1 p (.inl fetch)
    · obtain rfl := List.mem_singleton.mp ha
      cases read
  · rintro p ⟨a,ha,_,r⟩
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨j,lt,rfl⟩ := r
    exact .inr (.inl (inside_slot ready i _
      (caller_region_contains_offset _ (ready.slot i).1 j lt)))

theorem args_safe (ctx : IndexMark.Context base b stk fixed u)
    (ready : b.Ready q) (lt : k < j.phase.count q) (pos : Located base (itemBlock j.phase) s) :
    Allowed (ownership b stk fixed) (j.argumentsTrace s.pc (s.sp) b q k) := by
  unfold Located at pos
  rw [pos]
  intro e seen
  cases j <;> simp only [phase,itemBlock,Block.offset,argumentsTrace,BitVec.add_assoc,
    List.mem_cons,List.not_mem_nil,or_false] at seen
  · rcases seen with rfl|rfl|rfl|rfl|rfl
    · exact IndexMark.straight ctx.held 200 (by decide) _ _
    · exact IndexMark.straight ctx.held 204 (by decide) _ _
    · exact IndexMark.straight ctx.held 208 (by decide) _ _
    · exact slot_store ready ⟨k,lt⟩ _ _ ctx.held
    · exact IndexMark.straight ctx.held 216 (by decide) _ _
  · rcases seen with rfl|rfl|rfl
    · exact IndexMark.straight ctx.held 296 (by decide) _ _
    · exact IndexMark.straight ctx.held 300 (by decide) _ _
    · exact IndexMark.straight ctx.held 304 (by decide) _ _
  · rcases seen with rfl|rfl|rfl
    · exact IndexMark.straight ctx.held 336 (by decide) _ _
    · exact IndexMark.straight ctx.held 340 (by decide) _ _
    · exact IndexMark.straight ctx.held 344 (by decide) _ _

#print axioms args_safe
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
