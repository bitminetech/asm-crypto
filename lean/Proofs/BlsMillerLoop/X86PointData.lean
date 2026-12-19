import Proofs.BlsMillerLoop.X86FieldCall
import Proofs.BlsMillerLoop.X86PointPair

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure PointData (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack)
    (m : Arm64.Memory) (s : X86.Cpu) : Prop where
  room : 2712 ≤ k.depth
  table : ∀ add, PointTable b k start add m
  reads : ∀ add, PointReads start add auth
  same : Preserves b k m (memory s)

theorem PointData.after (h : PointData start auth b k m s)
    (_path : Path start auth s es t) (fixed : Preserves b k (memory s) (memory t)) :
    PointData start auth b k m t := by
  refine ⟨h.room,h.table,h.reads,h.same.trans fixed⟩

theorem PointData.ready (h : PointData start auth b k m s)
    (v : FieldReady b k start s auth) (sa : k.child.toNat % 16 = 8)
    (pos : s.rip = stepBase add start.rip) : PointReady b k start add s auth :=
  ⟨v.aligned,v.fits,v.top,sa,pos,h.reads add,v.placed,v.live,v.link,v.target,v.access⟩

#print axioms PointData.after
#print axioms PointData.ready

end Crypto.BlsMillerLoop.X86_64
