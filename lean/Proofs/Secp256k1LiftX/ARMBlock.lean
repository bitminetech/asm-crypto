import Proofs.Secp256k1LiftX.ARMCallBound
import Proofs.Secp256k1LiftX.ARMRootCheck

namespace Crypto.Secp256k1.LiftX.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open Arm64 (Instr)
open Crypto.ARM64.Linked (replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine fragment_replay checkStraightLine_permitted)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem Invocation.block {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {trace off} {ops : List Instr}
    (path : LinkedExecution (imageAt base) s trace u)
    (checked : checkStraightLine wrapperImage off ops = true)
    (site : u.pc = base + BitVec.ofNat 64 off)
    (live : (runDecoded ops u).status = .Running) :
    LinkedExecution (imageAt base) u (decodedEvents ops u) (runDecoded ops u) := by
  obtain ⟨events,replay⟩ := fragment_replay checked site (path.keeps_code (c.loaded .wrapper)) live
  rw [← replay.decoded_events]
  exact replay_linked (imageAt := imageAt base) (routine := Image.wrapper) replay (checkStraightLine_permitted checked)

end Crypto.Secp256k1.LiftX.ARM64
