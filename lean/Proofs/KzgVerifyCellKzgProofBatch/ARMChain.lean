import Proofs.KzgVerifyCellKzgProofBatch.ARMBlocks
import Proofs.KzgVerifyCellKzgProofBatch.CountPath

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open CountChecks (checks Frame frame)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

structure Context where
  base : Address

def Installed (c : Context) (s : State) : Prop :=
  (Calls.program .verify c.base).CodeLoaded s.mem

abbrev Path (c : Context) :=
  LinkedExecution (fun _ : Unit => Calls.program .verify c.base)

def Allowed (_c : Context) (k : Part) (s : State) : Prop :=
  (runDecoded (code k) s).status = .Running

variable {c : Context} {s t : State}

theorem keep {log} (path : Path c s log t) (image : Installed c s) : Installed c t :=
  path.keeps_code image

theorem step (k : Part) (pos : s.pc = c.base + BitVec.ofNat 64 (offset k))
    (image : Installed c s) (grants : Allowed c k s) :
    Path c s (decodedEvents (code k) s) (runDecoded (code k) s) :=
  replay k s pos image grants

theorem sameImage (image : Installed c s) (eq : t.mem = s.mem) : Installed c t := by
  unfold Installed
  rw [eq]
  exact image

theorem compare {l : Layout} {v : Input} {stack : Address}
    (valid : CountChecks.Valid v stack l.ptr (frame s))
    (entry : s.pc = c.base + 88#64) (image : Installed c s)
    (live : s.status = .Running) :
    Path c s (checks.run c.base s).2 (checks.run c.base s).1 := by
  have rule := CountChecks.rule v c.base stack l.ptr
  apply rule.replay (Path c) (fun a b => a.append b) s valid entry
  intro k t fr pos
  have mem : t.mem = s.mem := congrArg Frame.mem fr
  apply step (.compare k) (s := t) (c := c) pos (sameImage image mem)
  change frame t = frame s at fr
  have vt : CountChecks.Valid v stack l.ptr (frame t) := fr.symm ▸ valid
  have same := (rule.step k t vt pos).2.1
  exact (congrArg Frame.status (same.trans fr)).trans live

#print axioms keep
#print axioms compare
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Blocks
