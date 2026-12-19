import Proofs.BlsMillerLoop.X86Launch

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

structure FieldData (start : Cpu) (auth : Authority) (b : Buffers) (k : Stack) (m : Arm64.Memory) (s : X86.Cpu) : Prop where
  room : 2344 ≤ k.depth
  square : SquareTable b k (anchor start (squareBase start.rip)) m
  line : LineTable b k (anchor start (lineBase start.rip)) m
  readSquare : ∀ t : X86.Cpu, t.rip = squareBase start.rip → ∀ p, BlsFp12Square.X86_64.constants t p → CanRead auth p
  readLine : ∀ t : X86.Cpu, t.rip = lineBase start.rip → ∀ p, BlsFp12MulLineStandard.X86_64.constants t p → CanRead auth p
  same : Preserves b k m (memory s)

variable {m : Arm64.Memory} {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem FieldData.after (h : FieldData start auth b k m s)
    (_path : Path start auth s es t)
    (fixed : Preserves b k (memory s) (memory t)) : FieldData start auth b k m t :=
  ⟨h.room,h.square,h.line,
    h.readSquare,
    h.readLine,
    h.same.trans fixed⟩

theorem FieldData.squareEntry (h : FieldData start auth b k m s)
    (v : FieldReady b k start s auth) (a : SquareArgs b s) (pc : s.rip = squareBase start.rip)
    (data : Acc (memory s) b.f f) :
    ∃ c : BlsFp12Square.X86_64.Invocation (squareBase start.rip),
      c.cpu = s ∧ c.authority = restrict auth (BlsFp12Square.X86_64.scope s) := by
  exact a.entry v pc h.room h.square h.same
    (h.readSquare s pc) data

theorem FieldData.lineEntry (h : FieldData start auth b k m s)
    (v : FieldReady b k start s auth) (a : MultiplyArgs b s) (pc : s.rip = lineBase start.rip)
    (data : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.X86_64.Invocation (lineBase start.rip),
      c.cpu = s ∧ c.authority = restrict auth (BlsFp12MulLineStandard.X86_64.scope s) := by
  have room : 1704 ≤ k.depth := (by have := h.room;omega)
  exact a.entry v pc room h.line h.same
    (h.readLine s pc) data

#print axioms FieldData.after
#print axioms FieldData.squareEntry
#print axioms FieldData.lineEntry

end Crypto.BlsMillerLoop.X86_64
