import Proofs.Secp256k1LiftX.ARMRange

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 700000

open Crypto.ARM64.Linked (LinkedExecution)

def rangeTrace (s : State) := Crypto.HMACSHA256.ARM64.decodedEvents checkX (dispatch s)

theorem Invocation.parse_path {base : BitVec 64} {s : State} (c : Invocation base s)
    (site : (dispatch s).pc = base + 64#64) :
    LinkedExecution (imageAt base) (dispatch s) (rangeTrace s) (parsed s) :=
  c.block c.start_path coordinate_checked site (c.parse site).engine.regs.live

end Crypto.Secp256k1.LiftX.ARM64
