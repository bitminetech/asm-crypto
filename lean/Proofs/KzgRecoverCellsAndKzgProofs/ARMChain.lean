import Proofs.KzgRecoverCellsAndKzgProofs.ARMBlocks

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3800000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.ARM64.Linked (LinkedExecution)

structure Context where
  base : Address

def Installed (c : Context) (s : State) : Prop :=
  (Calls.program .recover c.base).CodeLoaded s.mem

abbrev Path (c : Context) :=
  LinkedExecution (fun _ : Unit => Calls.program .recover c.base)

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

#print axioms keep
#print axioms step
#print axioms sameImage
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Blocks
