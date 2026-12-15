import Proofs.Secp256k1LiftX.ARMDispatch

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 1300000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

def startTrace (s : State) := decodedEvents prologue s

theorem Invocation.start_path {base : BitVec 64} {s : State} (c : Invocation base s) :
    LinkedExecution (imageAt base) s (startTrace s) (dispatch s) := by
  have pc : s.pc = base + BitVec.ofNat 64 0 := by rw [c.start]; simp
  exact c.block (.nil _ c.live) prologue_checked pc c.dispatched.regs.live

end Crypto.Secp256k1.LiftX.ARM64
