import Proofs.KzgVerifyCellKzgProofBatch.ARMIntegrateArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.ARM64
open Blocks (Context Installed Path)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

variable {c : Context} {b : Child} {s t : State}

def launch (c : Context) (b : Child) (s : State) := Calls.entered (call b) c.base s

def trace (c : Context) (b : Child) (s : State) :=
  Calls.callLog (call b) c.base s.sp

structure Site (c : Context) (b : Child) (s : State) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (call b).1
  image : Installed c s
  live : s.status = .Running

theorem Site.path (h : Site c b s) : Path c s (trace c b s) (launch c b s) := by
  exact Calls.call_replay (base := c.base) s (member b) h.pc h.image h.live

theorem Site.paired (_h : Site c b s) (_g : Site c b t) (same : s.sp = t.sp) :
    trace c b s = trace c b t := by
  rw [trace,trace,same]

#print axioms Site.path
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Entrance.Integrate
