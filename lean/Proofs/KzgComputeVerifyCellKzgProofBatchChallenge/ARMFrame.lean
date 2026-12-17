import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMScreen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Kzg.FrPow.ARM64 (SaveGrants)
open Crypto.HMACSHA256.ARM64 (enteredState frameMem writeWords_outside writeWords_word writeWords_canRead)
open Crypto.Kzg.ComputeChallenge.ARM64 (FinishReady)

def spill (s : State) : Region := ⟨s.sp - 96#64,96⟩
def saved (s : State) := enteredState s 96

variable {s u : State} {b : Buffers} {q : Request}

theorem saved_away (valid : (spill s).Valid) {r : Region} (apart : (spill s).Disjoint r) :
    Same s.mem (saved s).mem r := by
  intro p hit
  have outside := caller_outside_delta _ valid p (fun h => apart p ⟨h,hit⟩)
  exact writeWords_outside s.mem (s.sp - 96#64) (fun i => s.readReg64 (Crypto.HMACSHA256.ARM64.savedRegister i)) 12 p outside

theorem saved_inputs (v : b.Valid q) (valid : (spill s).Valid)
    (apart : ∀ r ∈ b.shared, (spill s).Disjoint r)
    (scratch : (spill s).Disjoint b.scratch)
    (a : b.Headers q s.mem) (p : b.Payload q s.mem) :
    b.Headers q (saved s).mem ∧ b.Payload q (saved s).mem := by
  have keep : b.InputsKept s.mem (saved s).mem :=
    fun r hr => saved_away valid (apart r hr)
  exact ⟨a.transport v keep (saved_away valid scratch),p.transport v keep⟩

theorem restore_saved (valid : (spill s).Valid)
    (same : Same (saved s).mem u.mem (spill s))
    (stack : u.sp = s.sp - 96#64) (grants : SaveGrants s)
    (read : ∀ i : Fin 12, s.mem.canRead (s.sp - 96#64 + BitVec.ofNat 64 (8 * i.val)) 8 = true) :
    FinishReady s u := by
  refine ⟨stack,?_,?_,?_⟩
  · simp [State.spAligned,stack,grants.saveAligned]
  · intro i
    rw [stack,Crypto.ARM64.Imported.canRead_cells_eq u.mem (saved s).mem _ 8 (fun j hj => by
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact same _ (caller_region_contains_offset (spill s) valid (8 * i.val + j)
        (by change _ < 96;have := i.isLt;omega)))]
    exact writeWords_canRead s.mem _ _ _ _ _ (read i)
  · intro i
    rw [stack]
    exact (same.word valid (8 * i.val) (by change _ ≤ 96;have := i.isLt;omega)).trans
      (writeWords_word s.mem _ _ 12 i.val i.isLt (by decide))

#print axioms saved_inputs
#print axioms restore_saved
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
