import Proofs.Secp256k1Decompress.ARMRestore

namespace Crypto.Secp256k1.Decompress.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 550000

open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (decodedEvents)

theorem epilogue_checked : Crypto.Poly1305.ARM64.checkStraightLine wrapperImage 148 leave = true := by decide +kernel

def leaveTrace (u : State) := decodedEvents leave u

theorem Invocation.exit_path {base : BitVec 64} {s : State} (c : Invocation base s) {u : State} {tr}
    (path : LinkedExecution (imagesAt base) s tr u) (d : Result base s u) :
    LinkedExecution (imagesAt base) u (leaveTrace u) (runDecoded leave u) ∧ Returned s u (runDecoded leave u) := by
  have ret := (c.restore path d).1
  exact ⟨c.block path epilogue_checked d.next ret.live,ret⟩

theorem leave_public {base : BitVec 64} {s t : State} {u v : State} {p q}
    (left : Invocation base s) (right : Invocation base t) (same : SamePublic s t)
    (runA : LinkedExecution (imagesAt base) s p u) (runB : LinkedExecution (imagesAt base) t q v)
    (x : Result base s u) (y : Result base t v) :
    leaveTrace u = leaveTrace v := by
  have stack := x.stack.trans (same.local_eq.trans y.stack.symm)
  have pc := x.next.trans y.next.symm
  rw [leaveTrace,leaveTrace,(left.restore runA x).2,(right.restore runB y).2,stack,pc,same.link]

end Crypto.Secp256k1.Decompress.ARM64
