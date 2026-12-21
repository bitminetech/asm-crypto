import Proofs.KzgVerifyCellKzgProofBatch.RISCVChallengeTrace

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 4200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
open Blocks (Context Path)
open Table (Prefix)
open EthLib.Cryptography.Kzg (CosetEvals KZGProof)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.RISCV64 (CPU Access)

def call : CellRoutine.Call := ⟨524,"crypto_kzg_cell_challenge",-1424⟩
def launch (c : Context) (s : CPU) := Calls.entered call c.base (cpu s)
def log (_c : Context) (s : CPU) :=
  events s ++ [[Access.fetch (cpu s).pc 4]]

theorem member : call ∈ Calls.calls .verify := by
  decide +kernel

abbrev Launch := Start

variable {c : Context} {l : Layout} {v : Input} {s t u w : CPU} {p : Prefix}
  {ys : List CosetEvals} {ps : List KZGProof}

theorem Launch.run (h : Launch c l v u p ys ps s) : Path c s (log c s) (launch c s) := by
  have image := Blocks.keep h.path h.done.image
  obtain ⟨fetch,grant,seen,out⟩ := Calls.call_replay (base := c.base) (cpu s) member
    h.effect.2.2.1 image.1.bytes image.2
  have tail : Placed.Path .verify c.base (cpu s)
      [(Calls.call call).accesses (cpu s)]
      ((Calls.call call).step (cpu s)) := .step fetch grant (.nil _)
  rw [seen,out] at tail
  exact h.path.append tail

theorem Launch.pair (h : Launch c l v u p ys ps s) (g : Launch c l v w p ys ps t)
    (sp : s.reg 2 = t.reg 2) :
    ∃ xs, Path c s xs (launch c s) ∧ Path c t xs (launch c t) ∧ xs.length = 28 := by
  have eq : log c s = log c t := by
    rw [log,log,h.trace g sp,h.effect.2.2.1,g.effect.2.2.1]
  exact ⟨_,h.run,eq.symm ▸ g.run,rfl⟩

#print axioms member
#print axioms Launch.run
#print axioms Launch.pair
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Challenge
