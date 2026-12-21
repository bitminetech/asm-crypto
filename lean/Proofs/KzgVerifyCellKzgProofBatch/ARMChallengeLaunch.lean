import Proofs.KzgVerifyCellKzgProofBatch.ARMChallengeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported

def call : CellRoutine.Call := ⟨684,"crypto_kzg_cell_challenge",-1088⟩
def launch (c : Context) (s : State) := Calls.entered call c.base (cpu s)
def log (c : Context) (s : State) :=
  events s ++ Calls.callLog call c.base (cpu s).sp

theorem member : call ∈ Calls.calls .verify := by
  decide +kernel

abbrev Launch := Start

variable {c : Context} {l : Layout} {v : Input} {s t u w : State} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Launch.run (h : Launch c l v u p ys ps s) : Path c s (log c s) (launch c s) := by
  have image := Blocks.keep h.path h.done.image
  have live := h.effect.1.2.2.2.2.2.2.2.2.2.trans h.done.live
  have tail := Calls.call_replay (base := c.base) (cpu s) member h.effect.2.2.1 image live
  exact h.path.append tail

theorem Launch.pair (h : Launch c l v u p ys ps s) (g : Launch c l v w p ys ps t)
    (sp : s.sp = t.sp) :
    ∃ xs, Path c s xs (launch c s) ∧ Path c t xs (launch c t) ∧ xs.length = 22 := by
  have eq : log c s = log c t := by
    rw [log,log,h.trace g sp,h.effect.1.1,g.effect.1.1,sp]
  exact ⟨_,h.run,eq.symm ▸ g.run,rfl⟩

#print axioms member
#print axioms Launch.run
#print axioms Launch.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Challenge
