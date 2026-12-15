import Proofs.Secp256k1Decompress.ARMStore

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.ARM64.Linked (LinkedExecution)
open EthLib.Base.ByteOrder (toBE)

theorem Invocation.write_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (y : Bool) (p : Positioned base s u (atStore y)) :
    LinkedExecution (imagesAt base) u (storeTrace y u) (store y u) ∧ Stored base s u (store y u) y := by
  have result : Stored base s u (store y u) y := by
    cases y
    · exact c.store_false path p
    · exact c.store_true path p
  exact ⟨c.block path (off := atStore y) (ops := storeCode y) (by cases y <;> decide +kernel)
    p.pc result.pos.live,result⟩

end Crypto.Secp256k1.Decompress.ARM64
