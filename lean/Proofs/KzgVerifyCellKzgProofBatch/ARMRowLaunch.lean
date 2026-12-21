import Proofs.KzgVerifyCellKzgProofBatch.ARMRowArgs

set_option autoImplicit false
set_option maxRecDepth 42000
set_option maxHeartbeats 3600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows

open Blocks (Context Installed Path)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def prepared (r : Rows) (s : State) := runDecoded (args r) s

def launched (c : Context) (r : Rows) (s : State) :=
  Calls.entered (call r) c.base (prepared r s)

def launchLog (c : Context) (r : Rows) (s : State) :=
  decodedEvents (args r) s ++ Calls.callLog (call r) c.base (prepared r s).sp

structure Body (c : Context) (r : Rows) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (bodyStart r)
  image : Installed c s
  live : s.status = .Running
  reads : Readable r s

variable {c : Context} {r : Rows} {s t : State}

theorem Body.pcAtCall (h : Body c r s) :
    (prepared r s).pc = c.base + BitVec.ofNat 64 (call r).1 := by
  rw [prepared,(arguments r s h.reads).2.2.2.1,h.pc,BitVec.add_assoc]
  cases r <;> rfl

theorem Body.stack (h : Body c r s) :
    (prepared r s).sp = s.sp :=
  (arguments r s h.reads).2.2.2.2.1

theorem Body.run (h : Body c r s) :
    Path c s (launchLog c r s) (launched c r s) := by
  have live := (arguments r s h.reads).2.2.2.2.2.2.1.trans h.live
  have head := replay r .args s h.pc h.image live
  have image := Blocks.keep head h.image
  have tail := Calls.call_replay (base := c.base) (prepared r s) (member r) h.pcAtCall image live
  exact head.append tail

#print axioms Body.pcAtCall
#print axioms Body.run
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Rows
