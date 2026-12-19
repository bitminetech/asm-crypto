import Proofs.BlsMillerLoop.RISCVLaunch

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open Crypto.RISCV64 (CPU Instruction)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (execute scalar scalar_step Op)
open Crypto.BlsFp12CyclotomicPow.RISCV64 (copyCycle zeroCycle loop loopObservations observations DataGrants)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.RISCV64 (Branch reg_zero)
open Crypto.Keccak256 (byteLength)
open Crypto.RISCV64 (Addr)
open EthLib.Cryptography.Bls (Fp12)
variable {start : CPU} {s t : Crypto.RISCV64.CPU} {es : Trace} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}

structure FieldData (start : CPU) (b : Buffers) (k : Stack) (m : Arm64.Memory) (s : Crypto.RISCV64.CPU) : Prop where
  room : 2528 ≤ k.depth
  square : SquareTable b k (anchor start (squareBase start.pc)) m
  line : LineTable b k (anchor start (lineBase start.pc)) m
  readSquare : ∀ t : Crypto.RISCV64.CPU, t.pc = squareBase start.pc → ∀ p, BlsFp12Square.RISCV64.constants t p → s.mem.canRead p 1 = true
  readLine : ∀ t : Crypto.RISCV64.CPU, t.pc = lineBase start.pc → ∀ p, BlsFp12MulLineStandard.RISCV64.constants t p → s.mem.canRead p 1 = true
  same : Preserves b k m (memory s)

  placed : ∃ scope, Placement start scope
  ram : FieldRAM b k
  suffix : ∀ t : CPU, t.pc = squareBase start.pc → SquareSuffix t m

variable {m : Arm64.Memory} {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

theorem FieldData.after (h : FieldData start b k m s)
    (path : Path start s es t)
    (fixed : Preserves b k (memory s) (memory t)) : FieldData start b k m t :=
  ⟨h.room,h.square,h.line,
    fun u pc p hit => keep_read path p (h.readSquare u pc p hit),
    fun u pc p hit => keep_read path p (h.readLine u pc p hit),
    h.same.trans fixed,h.placed,h.ram,h.suffix⟩

theorem FieldData.squareEntry (h : FieldData start b k m s)
    (v : FieldReady b k start s) (a : SquareArgs b s) (pc : s.pc = squareBase start.pc)
    (data : Acc (memory s) b.f f) :
    ∃ c : BlsFp12Square.RISCV64.Invocation (squareBase start.pc),
      c.cpu = squareView s := by
  obtain ⟨scope,place⟩ := h.placed
  have suffix := (h.square.move (t := s) pc).suffix h.same (h.suffix s pc)
  exact a.entry v pc h.room h.square h.same place h.ram suffix
    (h.readSquare s pc) data

theorem FieldData.lineEntry (h : FieldData start b k m s)
    (v : FieldReady b k start s) (a : MultiplyArgs b s) (pc : s.pc = lineBase start.pc)
    (data : Pending b (memory s) add left right r f) :
    ∃ c : BlsFp12MulLineStandard.RISCV64.Invocation (lineBase start.pc),
      c.cpu = lineView s := by
  obtain ⟨scope,place⟩ := h.placed
  have room : 1840 ≤ k.depth := (by have := h.room;omega)
  exact a.entry v pc room h.line h.same place h.ram
    (h.readLine s pc) data

#print axioms FieldData.after
#print axioms FieldData.squareEntry
#print axioms FieldData.lineEntry

end Crypto.BlsMillerLoop.RISCV64
