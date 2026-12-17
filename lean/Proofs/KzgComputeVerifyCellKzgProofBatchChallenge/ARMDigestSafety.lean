import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMDigestEvents
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 30000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : State} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {r d : Runtime base b q fixed} {tick : Nat} {es : Trace}

open Crypto.Reference.KzgCellIndices (check)
variable {x y z t : Point}

open Iteration (Record record)
variable {f g : Record} {n m ta tb : Nat}

variable {entries : Array CellChallenge.Entry}
open Crypto.HMACSHA256.ARM64 (decodedEvents)

namespace DigestArgs

open Crypto.Baseline (CallAccess)

def trace (base sp : Address) (b : Buffers) (q : Request) :=
  events (base + BitVec.ofNat 64 Block.hashArgs.offset) sp b q

theorem input_safe (ready : b.Ready q) (off : Nat) (bound : off + 8 ≤ 56)
    (j : Nat) (lt : j < 8) :
    (ownership b stk fixed).protected (b.request.base + BitVec.ofNat 64 off + BitVec.ofNat 64 j) := by
  have req := ready.inside b.request (by simp)
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact .inr (.inr (.inl (req.2 _ (caller_region_contains_offset _ req.1 _
    (by change _ < 56;omega)))))

theorem read_access (ready : b.Ready q) (off : Nat) (bound : off + 8 ≤ 56)
    (addr : Address) (eq : addr = b.request.base + BitVec.ofNat 64 off)
    (rom : ∀ n < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n))
    (pc : Nat) (inside : pc + 4 ≤ 624) (next sp : Address) :
    CallAccess (ownership b stk fixed)
      (observedAccessEvent ⟨base + BitVec.ofNat 64 pc,next,sp,sp,[⟨false,addr,8⟩]⟩) := by
  refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro p (fetch|⟨a,ha,_,j,lt,rfl⟩)
    · exact (IndexMark.straight rom pc inside next sp).1 p (.inl fetch)
    · obtain rfl := List.mem_singleton.mp ha
      subst addr
      exact input_safe ready off bound j lt
  · rintro p ⟨a,ha,write,_⟩
    obtain rfl := List.mem_singleton.mp ha
    cases write

theorem store_access (ready : b.Ready q) (next sp : Address)
    (rom : ∀ n < 624, (ownership b stk fixed).protected (base + BitVec.ofNat 64 n)) :
    CallAccess (ownership b stk fixed) (observedAccessEvent
      ⟨base + 408#64,next,sp,sp,[⟨true,(b.work q.m q.n).base,8⟩]⟩) := by
  obtain ⟨valid,_,sub⟩ := ready.slices (r := b.workHead q.m)
    (List.mem_append_left _ (by simp [Buffers.localReads]))
  refine ⟨?_,?_,fun _ h => h.elim,fun _ h => h.elim⟩
  · rintro p (fetch|⟨a,ha,read,_⟩)
    · exact (IndexMark.straight rom 408 (by decide) next sp).1 p (.inl fetch)
    · obtain rfl := List.mem_singleton.mp ha
      cases read
  · rintro p ⟨a,ha,_,r⟩
    obtain rfl := List.mem_singleton.mp ha
    obtain ⟨j,lt,rfl⟩ := r
    exact .inr (.inl (sub _ (caller_region_contains_offset _ valid j lt)))

theorem safe (ctx : IndexMark.Context base b stk fixed s) (ready : b.Ready q) (sp : Address) :
    Allowed (ownership b stk fixed) (trace base sp b q) := by
  intro e seen
  simp only [trace,Block.offset,events,BitVec.add_assoc,List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact IndexMark.straight ctx.held 364 (by decide) _ _
  · exact IndexMark.straight ctx.held 368 (by decide) _ _
  · exact IndexMark.straight ctx.held 372 (by decide) _ _
  · exact IndexMark.straight ctx.held 376 (by decide) _ _
  · exact read_access ready 0 (by decide) b.request.base (by simp) ctx.held 380 (by decide) _ _
  · exact read_access ready 16 (by decide) (b.request.base+16#64) rfl ctx.held 384 (by decide) _ _
  · exact IndexMark.straight ctx.held 388 (by decide) _ _
  · exact IndexMark.straight ctx.held 392 (by decide) _ _
  · exact IndexMark.straight ctx.held 396 (by decide) _ _
  · exact IndexMark.straight ctx.held 400 (by decide) _ _
  · exact IndexMark.straight ctx.held 404 (by decide) _ _
  · exact store_access ready _ _ ctx.held

#print axioms safe
end DigestArgs
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
