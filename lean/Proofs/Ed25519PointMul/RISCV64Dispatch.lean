import Proofs.Ed25519PointMul.RISCV64State

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace observePolyCode forwardEven)
open Crypto.Ed25519.PointEncode.ARM64 (slice)
open Crypto.Keccak256 (byteLength)
set_option maxRecDepth 12000

inductive Child where
  | double
  | add

def Child.code : Child → List Op
  | .double => doubleCode
  | .add => addCode

def Child.start : Child → Nat
  | .double => 69
  | .add => 72

def Child.count : Child → Nat
  | .double => 3
  | .add => 4

def Child.entry : Child → Nat
  | .double => 172
  | .add => 180

def Child.continuation : Child → Nat
  | .double => 180
  | .add => 190

def Child.target : Child → Nat
  | .double => doubleOffset
  | .add => addOffset

def Child.input (ch : Child) (s : CPU) : Region :=
  match ch with
  | .double => accumulatorRegion s
  | .add => doubledRegion s

def Child.output (ch : Child) (s : CPU) : Region :=
  match ch with
  | .double => doubledRegion s
  | .add => accumulatorRegion s

def Child.scratch (ch : Child) (s : CPU) : Region :=
  match ch with
  | .double => doubleStack s
  | .add => addStack s

def called (ch : Child) (s : CPU) : CPU := execute ch.code s

structure Dispatch {base : Addr} (c : Call base) (ch : Child) (s u : CPU) : Prop where
  path : Trace base c.cpu s (observePolyCode ch.code s) u
  pc : u.pc = base + BitVec.ofNat 64 ch.target
  link : u.reg 1#5 = base + BitVec.ofNat 64 ch.continuation
  stack : u.reg 2#5 = (frameRegion c.cpu).base
  left : u.reg 10#5 = (ch.input c.cpu).base
  next : u.reg 11#5 = (if ch.start = 69 then ch.output c.cpu else snapshotRegion c.cpu).base
  addOut : ch.start = 72 → u.reg 12#5 = (ch.output c.cpu).base
  saved : ∀ r : Reg, r = 8#5 ∨ r = 9#5 ∨ r = 18#5 ∨ r = 3#5 ∨ r = 4#5 → u.reg r = s.reg r
  mem : u.mem = s.mem

set_option maxHeartbeats 7500000 in
theorem dispatch {base : Addr} (c : Call base) (ch : Child) {s : CPU} {events : List (List Access)}
    (prefixRun : Trace base c.cpu c.start events s)
    (pc : s.pc = base + BitVec.ofNat 64 ch.entry)
    (stack : s.reg 2#5 = (frameRegion c.cpu).base) :
    Dispatch c ch s (called ch s) := by
  have evenBase : base.toNat % 2 = 0 := by have := c.aligned; omega
  have even : s.pc.toNat % 2 = 0 :=
    pc.symm ▸ forwardEven _ _ evenBase (show ch.entry % 2 = 0 by cases ch <;> decide)
  have replay : Trace base c.cpu s (observePolyCode ch.code s) (called ch s) :=
    segment (start := ch.start) (count := ch.count) ch.code (c.wrapper.native prefixRun)
      (by rw [pc, show byteLength (prefixImage ch.start) = ch.entry by cases ch <;> decide +kernel])
      even (by cases ch <;> decide +kernel) (by cases ch <;> unfold ChunkPacked <;> decide +kernel)
      (by cases ch <;> decide +kernel) (by cases ch <;> decide +kernel) (by cases ch <;> decide +kernel)
      (c.permissions.preserved prefixRun.permissions) (by
        intro a has
        have no : dataEvents ch.code s = [] := by cases ch <;> rfl
        rw [no] at has
        exact False.elim (List.not_mem_nil has))
  have stackValue : s.regs[2] = (stackRegion c.cpu).base + 752#64 := stack
  refine ⟨replay, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    try (intro r which; rcases which with rfl | rfl | rfl | rfl | rfl)
  all_goals
    cases ch <;> simp only [Child.entry] at pc <;> simp (config := {decide := true}) [called, Child.code, Child.target, Child.continuation,
      Child.input, Child.output, Child.entry, Child.start, doubleCode, addCode, execute, Op.step, Crypto.Poly1305.RISCV64.scalar,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step, CPU.advance, CPU.put, CPU.reg, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
      BitVec.add_assoc, pc, stackValue, frameRegion, accumulatorRegion, doubledRegion, snapshotRegion, slice,
      doubleOffset, addOffset]

end Crypto.Ed25519.PointMul.RISCV64
