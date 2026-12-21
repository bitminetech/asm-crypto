import Proofs.KzgRecoverCellsAndKzgProofs.ARMRowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def prepared (s : State) := runDecoded (code .args) s

def launched (c : Context) (s : State) :=
  Calls.entered call c.base (prepared s)

def launchLog (c : Context) (s : State) :=
  decodedEvents (code .args) s ++ Calls.callLog call c.base (prepared s).sp

structure Body (c : Context) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset .args)
  image : Installed c s
  live : s.status = .Running

variable {c : Context} {s t : State}

theorem Body.pcAtCall (h : Body c s) :
    (prepared s).pc = c.base + BitVec.ofNat 64 call.1 := by
  rw [prepared,(arguments s).2.2.2.1,h.pc,BitVec.add_assoc]
  rfl

theorem Body.stack (_h : Body c s) :
    (prepared s).sp = s.sp :=
  (arguments s).2.2.2.2.1

theorem Body.run (h : Body c s) :
    Path c s (launchLog c s) (launched c s) := by
  have live := (arguments s).2.2.2.2.2.2.1.trans h.live
  have head := replay .args s h.pc h.image live
  have image := Blocks.keep head h.image
  have tail := Calls.call_replay (base := c.base) (prepared s) (member) h.pcAtCall image live
  exact head.append tail

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Entrance.Rows
