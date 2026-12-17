import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMIndexHistory
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
namespace IndexMark

variable {b : Buffers} {q : Request} {base : Address} {stk : Region} {fixed : Region → Prop}

theorem protected_item (v : b.Valid q) (i : Fin q.n) (p : Address)
    (hit : (b.commitmentIndices.item 8 i.val).Contains p) :
    (ownership b stk fixed).protected p :=
  .inl (.inl ⟨_,by simp [Buffers.shared],v.commitmentIndices.item_inside i.isLt p hit⟩)

theorem readable (v : b.Valid q) {s : State} (rights : AccessRights b stk fixed s)
    (i : Fin q.n) : s.mem.canRead (b.commitmentIndices.item 8 i.val).base 8 = true := by
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero] using
    caller_region_read _ _ (v.commitmentIndices.validItem i.isLt)
      (fun p hit => rights.read p (protected_item v i p hit)) 0 8 (by change 8 ≤ 8;decide)

variable (rom : ∀ j < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 j))
include rom

theorem straight (off : Nat) (fits : off + 4 ≤ 624) (next sp : Address) :
    CallAccess (ownership b stk fixed)
      (observedAccessEvent ⟨base + BitVec.ofNat 64 off,next,sp,sp,[]⟩) := by
  refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro p (⟨i,lt,rfl⟩|⟨a,ha,_⟩)
    · change (ownership b stk fixed).protected (base + BitVec.ofNat 64 off + BitVec.ofNat 64 i)
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact rom _ (by omega)
    · cases ha
  · rintro p ⟨a,ha,_⟩
    cases ha

theorem read_event (v : b.Valid q) (i : Fin q.n) (next sp : Address) :
    CallAccess (ownership b stk fixed)
      (observedAccessEvent ⟨base + 248#64,next,sp,sp,[⟨false,(b.commitmentIndices.item 8 i.val).base,8⟩]⟩) := by
  refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro p (fetch|⟨a,ha,_,j,lt,rfl⟩)
    · exact (straight rom 248 (by decide) next sp).1 p (.inl fetch)
    · obtain rfl := List.mem_singleton.mp ha
      exact protected_item v i _
        (caller_region_contains_offset _ (v.commitmentIndices.validItem i.isLt) j lt)
  · rintro p ⟨a,ha,write,_⟩
    obtain rfl := List.mem_singleton.mp ha
    cases write

theorem within (v : b.Valid q) (sp : Address) (mark : IndexMark q) :
    Allowed (ownership b stk fixed) (publicEvents b base sp mark) := by
  intro e seen
  cases mark <;> simp only [publicEvents,block,Block.offset,events,BitVec.add_assoc,List.mem_cons,
    List.not_mem_nil,or_false] at seen
  · rcases seen with rfl|rfl
    · exact straight rom 240 (by decide) _ _
    · exact straight rom 244 (by decide) _ _
  · rcases seen with rfl|rfl|rfl
    · exact read_event rom v _ _ _
    · exact straight rom 252 (by decide) _ _
    · exact straight rom 256 (by decide) _ _
  · rcases seen with rfl|rfl
    · exact straight rom 260 (by decide) _ _
    · exact straight rom 264 (by decide) _ _

#print axioms within
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
