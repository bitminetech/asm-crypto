import Proofs.KzgVerifyCellKzgProofBatch.ARMCombinationPrepare

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 5600000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
open Arm64 Crypto.ARM64.Imported
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open VerifyBlobKzgProofBatch.ARM64.LinearArgs (Store store arrange prepared)
open Blocks (Context Installed Path)
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64

variable {c : Context} {k : Linear} {s t : State} {v : Input} {l : Layout} {a : Values}

def launch (c : Context) (k : Linear) (s : State) := Calls.entered (call k) c.base (args k s)

def trace (c : Context) (k : Linear) (s : State) :=
  decodedEvents (code k) s ++
    Calls.callLog (call k) c.base (args k s).sp

def steps (_k : Linear) : Nat := 17

structure Start (c : Context) (k : Linear) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (offset k)
  image : Installed c s
  live : s.status = .Running
  read : Read k s
  write : Store (runDecoded (fetch k) s)

attribute [local irreducible] args

theorem Start.atCall (h : Start c k s) :
    (args k s).pc = c.base + BitVec.ofNat 64 (call k).1 := by
  rw [(effect k s h.read h.write).2.1,h.pc,BitVec.add_assoc]
  cases k <;> rfl

theorem Start.path (h : Start c k s) : Path c s (trace c k s) (launch c k s) := by
  have live := (effect k s h.read h.write).1.2.2.2.2.2.2.2.2.2.trans h.live
  have grant : Grants c k s := by unfold args at live; exact live
  have pre : Path c s (decodedEvents (code k) s) (args k s) := by
    unfold args
    exact replay k s h.pc h.image grant
  have after := Blocks.keep pre h.image
  have step := Calls.call_replay (base := c.base) (args k s) (member k) h.atCall after live
  exact pre.append step

theorem Start.paired (h : Start c k s) (g : Start c k t)
    (sp : s.sp = t.sp) (ptr : word s 80 = word t 80) :
    ∃ log, Path c s log (launch c k s) ∧ Path c t log (launch c k t) ∧ log.length = steps k := by
  have pc := h.pc.trans g.pc.symm
  have eq := same_trace k s t h.read h.write g.read g.write pc sp ptr
  have same : trace c k s = trace c k t := by
    rw [trace,trace,eq,
      (effect k s h.read h.write).1.1,(effect k t g.read g.write).1.1,sp]
  refine ⟨_,h.path,same.symm ▸ g.path,?_⟩
  cases k <;> rfl

#print axioms Start.atCall
#print axioms Start.path
#print axioms Start.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Combination
