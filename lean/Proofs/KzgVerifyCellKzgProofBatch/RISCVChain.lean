import Proofs.KzgVerifyCellKzgProofBatch.RISCVBlocks
import Proofs.KzgVerifyCellKzgProofBatch.CountPath

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Baseline (Address)
open CountChecks (checks Frame frame)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute CodeGrants observations)
open Crypto.AES128CTR.RISCV64 (DataGrants)

structure Context where
  base : Address

def Installed (c : Context) (s : CPU) : Prop :=
  Placed.Installed .verify c.base s ∧ CodeGrants (Calls.bytes .verify) c.base s

abbrev Path (c : Context) :=
  Placed.Path .verify c.base

def Allowed (_c : Context) (k : Part) (s : CPU) : Prop :=
  DataGrants ((code k).map lower) s

variable {c : Context} {s t : CPU}

theorem keep {log} (path : Path c s log t) (image : Installed c s) : Installed c t :=
  Placed.keeps_code path image.1 image.2

theorem step (k : Part) (pos : s.pc = c.base + BitVec.ofNat 64 (offset k))
    (image : Installed c s) (grants : Allowed c k s) :
    Path c s (observations (code k) s) (execute (code k) s) :=
  replay k s pos image.1 image.2 grants

theorem sameImage (image : Installed c s) (eq : t.mem = s.mem) : Installed c t := by
  refine ⟨⟨?_,?_⟩,image.2.align,?_⟩
  · unfold Calls.readCode
    rw [eq]
    exact image.1.bytes
  · rw [eq]
    exact image.1.readOnly
  · rw [eq]
    exact image.2.executable

theorem compare {l : Layout} {v : Input} {stack : Address}
    (valid : CountChecks.Valid v stack l.ptr (frame s))
    (entry : s.pc = c.base + 64#64) (image : Installed c s)
    (grants : ∀ k t, frame t = frame s → t.pc = c.base + checks.enter k →
      Allowed c (.compare k) t) :
    Path c s (checks.run c.base s).2 (checks.run c.base s).1 := by
  have rule := CountChecks.rule v c.base stack l.ptr
  apply rule.replay (Path c) (fun a b => a.append b) s valid entry
  intro k t fr pos
  have mem : t.mem = s.mem := congrArg Frame.mem fr
  apply step (.compare k) (s := t) (c := c) pos (sameImage image mem)
  exact grants k t fr pos

#print axioms keep
#print axioms compare
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Blocks
