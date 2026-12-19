import Proofs.BlsMillerLoop.ARMLaunch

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

structure FieldData (base : Word) (b : Buffers) (k : Stack) (m : Arm64.Memory) (s : Arm64.State) : Prop where
  room : 2416 ≤ k.depth
  square : SquareTable b k base m
  line : LineTable b k base m
  readSquare : ∀ p, BlsFp12Square.ARM64.constantMember (squareBase base) p → s.mem.canRead p 1 = true
  readLine : ∀ p, BlsFp12MulLineStandard.ARM64.constantMember (lineBase base) p → s.mem.canRead p 1 = true
  same : Preserves b k m (memory s)

variable {m : Arm64.Memory} {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem FieldData.after (h : FieldData base b k m s)
    (path : Path base s es t)
    (fixed : Preserves b k (memory s) (memory t)) : FieldData base b k m t :=
  ⟨h.room,h.square,h.line,
    fun p hit => keep_read path p 1 (h.readSquare p hit),
    fun p hit => keep_read path p 1 (h.readLine p hit),
    h.same.trans fixed⟩

theorem FieldData.squareEntry (h : FieldData base b k m s)
    (v : FieldReady b k base s) (a : SquareArgs b s) (pc : s.pc = squareBase base)
    (data : Acc (memory s) b.f f) :
    ∃ c : BlsFp12Square.ARM64.Invocation (squareBase base),
      c.cpu = s := by
  exact a.entry v pc h.room h.square h.same
    (h.readSquare) data

theorem FieldData.lineEntry (h : FieldData base b k m s)
    (v : FieldReady b k base s) (a : MultiplyArgs b s) (pc : s.pc = lineBase base)
    (data : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.ARM64.Invocation (lineBase base),
      c.cpu = s := by
  have room : 1744 ≤ k.depth := (by have := h.room;omega)
  exact a.entry v pc room h.line h.same
    (h.readLine) data

#print axioms FieldData.after
#print axioms FieldData.squareEntry
#print axioms FieldData.lineEntry

end Crypto.BlsMillerLoop.ARM64
