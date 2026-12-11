import Proofs.Ed25519PointMul.RISCV64Loop

namespace Crypto.Ed25519.PointMul.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset run_linear_pc)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_byte writeWords_outside read64_byte)
open Crypto.ARM64.Imported (address_delta)
open Crypto.Ed25519.PointAdd.RISCV64 (pointAt)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_write_of_bytes)
open Crypto.BlsFpSqrt.ARM64.Restricted (restricted_write)
set_option maxRecDepth 12000
set_option maxHeartbeats 10000000

def copyPair (i : Nat) : List Op :=
  [scalar (.load .double 5 2 (wordOffset i)) 2, scalar (.store .double 5 8 (wordOffset i)) 4]

def copyCode : Nat → List Op
  | 0 => []
  | n + 1 => copyCode n ++ copyPair n

theorem outputShape : outputCode = copyCode 16 ++ [scalar (.addi 10 0 0) 2] := by decide +kernel

def copied (s : CPU) := execute outputCode s

private theorem copyPairEffect (s : CPU) (i : Nat) :
    let t := execute (copyPair i) s
    t.mem = s.mem.write64 (s.reg 8#5 + wordOffset i) (s.mem.read64 (s.reg 2#5 + wordOffset i)) ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.reg 8#5 = s.reg 8#5 := by
  simp (config := {decide := true}) [copyPair, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_write,
    Crypto.RISCV64.reg_advance, CPU.advance, CPU.put, CPU.write, CPU.reg]
  rfl

private theorem copyEffect (s : CPU) (n : Nat) (bound : n ≤ 16)
    (away : ∀ i : Fin 16, ∀ j : Fin 8, ∀ k < 128,
       s.reg 2#5 + BitVec.ofNat 64 (8 * i.val + j.val) ≠ s.reg 8#5 + BitVec.ofNat 64 k) :
    let t := execute (copyCode n) s
    t.mem = writeWords s.mem (s.reg 8#5) (fun i => s.mem.read64 (s.reg 2#5 + wordOffset i)) n ∧
      t.reg 2#5 = s.reg 2#5 ∧ t.reg 8#5 = s.reg 8#5 := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
    rw [copyCode, execute_append]
    let mid := execute (copyCode n) s
    have pre := ih (by omega)
    have move := copyPairEffect mid n
    refine ⟨?_, move.2.1.trans pre.2.1, move.2.2.trans pre.2.2⟩
    rw [move.1, show mid.reg 2#5 = _ from pre.2.1, show mid.reg 8#5 = _ from pre.2.2]
    have held : mid.mem.read64 (s.reg 2#5 + wordOffset n) = s.mem.read64 (s.reg 2#5 + wordOffset n) := by
      apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
      intro j
      rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add, show mid.mem = _ from pre.1]
      apply writeWords_outside
      by_contra! close
      let p := s.reg 2#5 + BitVec.ofNat 64 (8 * n + j.val)
      let k := (p - s.reg 8#5).toNat
      have addr : p = s.reg 8#5 + BitVec.ofNat 64 k := by
        change p = s.reg 8#5 + BitVec.ofNat 64 (p - s.reg 8#5).toNat
        rw [BitVec.ofNat_toNat]
        bv_omega
      exact away ⟨n, by omega⟩ j k (by change k < 8 * n at close; omega) addr
    rw [held, show mid.mem = _ from pre.1]
    rfl

theorem copiedMemory {base : Addr} (c : Call base) {s : CPU} (ready : LoopBoundary c s 0) :
    (copied s).mem = writeWords s.mem (outputRegion c.cpu).base
      (fun i => s.mem.read64 ((accumulatorRegion c.cpu).base + wordOffset i)) 16 := by
  have sp : s.reg 2#5 = (accumulatorRegion c.cpu).base := ready.stack
  have away (i : Fin 16) (j : Fin 8) (k : Nat) (hk : k < 128) :
       s.reg 2#5 + BitVec.ofNat 64 (8 * i.val + j.val) ≠ s.reg 8#5 + BitVec.ofNat 64 k := by
    rw [sp, ready.dest]
    intro eq
    have src := caller_region_contains_offset (accumulatorRegion c.cpu) (Crypto.Ed25519.PointEncode.ARM64.slice_valid c.stack.ram.noWrap (by change _ ≤ 1248; decide) (by decide))
      (8 * i.val + j.val) (by have := i.isLt; have := j.isLt; change _ < 128; omega)
    have dest := caller_region_contains_offset (outputRegion c.cpu) c.outputRAM.noWrap k hk
    rw [← eq] at dest
    exact c.stackOutput _ ⟨c.sliceContained (off := 752) (len := 128) (by decide) (by decide) src, dest⟩
  have noMem (u : CPU) : (execute [scalar (.addi 10 0 0) 2] u).mem = u.mem := rfl
  have shape : (copied s).mem = (execute (copyCode 16) s).mem := by
    unfold copied
    rw [outputShape, execute_append]
    exact noMem _
  refine shape.trans ?_
  have memory : (execute (copyCode 16) s).mem = _ := (copyEffect s 16 (by decide) away).1
  rw [sp, ready.dest] at memory
  exact memory

theorem copiedValue {base : Addr} (c : Call base) {s : CPU} (ready : LoopBoundary c s 0) :
    pointAt (copied s) (outputRegion c.cpu).base = pointAt s (accumulatorRegion c.cpu).base := by
  apply Vector.ext
  intro j hj
  let k : Fin 8 := ⟨j % 8, Nat.mod_lt _ (by decide)⟩
  have out := writeWords_byte s.mem (outputRegion c.cpu).base
    (fun i => s.mem.read64 ((accumulatorRegion c.cpu).base + wordOffset i)) 16
    (j / 8) k (by omega) (by decide)
  simp only [pointAt, Vector.getElem_ofFn, copiedMemory c ready]
  have addr (p : Addr) : p + BitVec.ofNat 64 (8 * (j / 8)) + BitVec.ofNat 64 k.val = p + BitVec.ofNat 64 j := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, show k.val = j % 8 from rfl, Nat.div_add_mod]
  rw [read64_byte, wordOffset, addr, addr] at out
  rw [out]

theorem copiedFrame {base : Addr} (c : Call base) {s : CPU} (ready : LoopBoundary c s 0)
    (p : Addr) (outside : ¬(outputRegion c.cpu).Contains p) :
    (copied s).mem.cells p = s.mem.cells p := by
  rw [copiedMemory c ready]
  apply writeWords_outside
  exact caller_outside_delta _ c.outputRAM.noWrap p outside

end Crypto.Ed25519.PointMul.RISCV64

