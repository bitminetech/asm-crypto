import Proofs.BlsMillerLoop.ARMFieldCall
import Proofs.BlsMillerLoop.ARMPointPair

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (pairSource pairTarget)
open Arm64 (Instr)
open Crypto.Poly1305.ARM64 (checkStraightLine)
open Crypto.BlsFp12CyclotomicPow.ARM64 (pairCopy zeroPair)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (decodeAt)
open Crypto.ARM64.Imported (instructionObservation)
open Arm64 (ConditionHolds)
open Crypto.ARM64.Imported (InstructionObservation allPerm_true_iff)
open EthLib.Cryptography.Bls (Fp12)
variable {base : Word} {s t : Arm64.State} {es : List InstructionObservation} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

structure PointData (base : Word) (b : Buffers) (k : Stack)
    (m : Arm64.Memory) (s : Arm64.State) : Prop where
  room : 2816 ≤ k.depth
  table : ∀ add, PointTable b k base add m
  reads : ∀ add, PointReads base add s
  same : Preserves b k m (memory s)

theorem PointData.after (h : PointData base b k m s)
    (path : Path base s es t) (fixed : Preserves b k (memory s) (memory t)) :
    PointData base b k m t := by
  refine ⟨h.room,h.table,?_,h.same.trans fixed⟩
  intro add
  have z := h.reads add
  exact ⟨fun p g => keep_read path p 1 (z.pool p g),
    fun p g => keep_read path p 1 (z.squared p g),
    fun op p g => keep_read path p 1 (z.square op p g),
    fun p g => keep_read path p 1 (z.neg p g),
    fun a p g => keep_read path p 1 (z.one a p g)⟩

theorem PointData.ready (h : PointData base b k m s)
    (v : FieldReady b k base s) (sa : k.child.toNat % 16 = 0)
    (pos : s.pc = stepBase add base) : PointReady b k base add s :=
  ⟨v.aligned,v.fits,v.top,sa,pos,h.reads add,v.code,v.live,v.access⟩

#print axioms PointData.after
#print axioms PointData.ready

end Crypto.BlsMillerLoop.ARM64
