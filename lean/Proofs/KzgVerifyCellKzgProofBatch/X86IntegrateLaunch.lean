import Proofs.KzgVerifyCellKzgProofBatch.X86IntegrateArgs

set_option autoImplicit false
set_option maxRecDepth 44000
set_option maxHeartbeats 5000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
open Crypto.Baseline (Address)
open Crypto.Kzg.BatchImages (CellRoutine)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Blocks (Context Installed)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

variable {c : Context} {b : Child} {s t : Cpu}

def launch (c : Context) (b : Child) (s : Cpu) := Calls.entered (call c.adx b) c.base s

def trace (c : Context) (b : Child) (s : Cpu) :=
  [(s.rip,Calls.call (call c.adx b),Calls.callPush s)]

structure Site (c : Context) (b : Child) (s : Cpu) : Prop where
  pc : s.rip = c.base + BitVec.ofNat 64 (call c.adx b).1
  image : Installed c s
  live : s.ms = none
  target : canonical (CellRoutine.target (call c.adx b) c.base) = true
  push : PermittedAccesses c.auth s (Calls.call (call c.adx b)) (Calls.callPush s)

theorem Site.path (h : Site c b s) : Path c s (trace c b s) (launch c b s) := by
  exact Native.lift (Placed.call_replay (base := c.base) s (member c.adx b)
    h.pc h.image h.live h.target h.push)

theorem Site.paired (h : Site c b s) (g : Site c b t) (same : s.regs.get .rsp = t.regs.get .rsp) :
    trace c b s = trace c b t := by
  rw [trace,trace,h.pc,g.pc,Calls.callPush,Calls.callPush,same]

#print axioms Site.path
#print axioms Site.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Entrance.Integrate
