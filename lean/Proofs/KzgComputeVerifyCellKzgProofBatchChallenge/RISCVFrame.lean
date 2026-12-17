import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVScreen
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (frameSlot enteredFrame_outside enteredFrame_slot)

def spill (s : CPU) : Region := ⟨s.reg 2#5 - 112#64,112⟩
def saved (s : CPU) := framed 0 s

variable {s u : CPU} {b : Buffers} {q : Request}

theorem saved_away (valid : (spill s).Valid) {r : Region} (apart : (spill s).Disjoint r) :
    Same s.mem (saved s).mem r := by
  intro p hit
  have outside := caller_outside_delta _ valid p (fun h => apart p ⟨h,hit⟩)
  rw [saved,(entered_frame_matches s).1]
  apply enteredFrame_outside
  simp only [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,BitVec.add_zero]
  exact Nat.le_trans (by decide : 104 ≤ 112) outside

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
    (stack : u.reg 2#5 = s.reg 2#5 - 112#64) (link : (s.reg 1#5).toNat % 2 = 0) :
    FinishReady s u := by
  refine ⟨stack,link,?_⟩
  intro i
  rw [stack]
  refine (same.word valid (8 * i.val) (by change _ ≤ 112;have := i.isLt;omega)).trans ?_
  rw [saved,(entered_frame_matches s).1]
  have result := enteredFrame_slot .key s i
  simp only [Crypto.HMACSHA256.RISCV64.HmacRoutine.frameSize,
    Crypto.HMACSHA256.RISCV64.HmacRoutine.savedOffset,Nat.zero_add] at result
  exact result

#print axioms saved_inputs
#print axioms restore_saved
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
