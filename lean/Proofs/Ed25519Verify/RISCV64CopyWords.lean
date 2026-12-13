import Proofs.Ed25519Verify.RISCV64FinalReplay

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Instruction Access reg_put reg_advance reg_write memory_put memory_advance)
open Crypto.Poly1305.RISCV64 (Op execute execute_append scalar dataEvents)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.RISCV64.SailPort hiding scalar

structure Copy32 where
  input : Reg
  output : Reg
  fromOffset : Nat
  toOffset : Nat
  loadBytes : Nat
  storeBytes : Nat

def Copy32.lane (c : Copy32) (i : Nat) : List Op :=
  [scalar (.load .double 5 c.input (BitVec.ofNat 64 (c.fromOffset + 8 * i))) c.loadBytes,
   scalar (.store .double 5 c.output (BitVec.ofNat 64 (c.toOffset + 8 * i))) c.storeBytes]

def Copy32.code (c : Copy32) : Nat → List Op
  | 0 => []
  | n + 1 => c.code n ++ c.lane n

def Copy32.from (c : Copy32) (s : CPU) := s.reg c.input + BitVec.ofNat 64 c.fromOffset
def Copy32.to (c : Copy32) (s : CPU) := s.reg c.output + BitVec.ofNat 64 c.toOffset
def Copy32.word (c : Copy32) (s : CPU) (i : Nat) := s.mem.read64 (c.from s + BitVec.ofNat 64 (8 * i))

private theorem Copy32.one (c : Copy32) (s : CPU) (i : Nat) (d : c.output ≠ 5#5) :
    (execute (c.lane i) s).mem = s.mem.write64 (c.to s + BitVec.ofNat 64 (8 * i)) (c.word s i) := by
  unfold Copy32.lane Copy32.to Copy32.word Copy32.from
  simp (config := {decide := true}) [execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Crypto.RISCV64.Width.load,
    Crypto.RISCV64.Width.store, reg_put, reg_advance, reg_write, memory_put, memory_advance, d]
  rw [BitVec.ofNat_add, BitVec.ofNat_add, ← BitVec.add_assoc, ← BitVec.add_assoc]
  by_cases z : c.output = 0#5
  · have zero : s.reg c.output = 0#64 := by rw [z]; exact Crypto.RISCV64.reg_zero s
    simp only [z, if_true, zero, if_pos rfl]
    rfl
  · simp only [if_neg z, if_false]

theorem Copy32.regKept (c : Copy32) (s : CPU) (n : Nat) (r : Reg) (d : r ≠ 5#5) :
    (execute (c.code n) s).reg r = s.reg r := by
  apply Crypto.Poly1305.RISCV64.execute_keeps_register
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [Copy32.code, List.all_append, ih]
    have ne : (5#5 == r) = false := by
      cases h : 5#5 == r
      · rfl
      · exact False.elim (d (beq_iff_eq.mp h).symm)
    change (!(5#5 == r) && true) = true
    simp only [ne, Bool.not_false, Bool.and_true]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 3500000 in
theorem Copy32.memory (c : Copy32) (s : CPU) (n : Nat) (fit : n ≤ 4)
    (src : c.input ≠ 5#5) (dst : c.output ≠ 5#5)
    (source : (⟨c.from s, 32⟩ : Region).Valid)
    (target : (⟨c.to s, 32⟩ : Region).Valid)
    (apart : (⟨c.to s, 32⟩ : Region).Disjoint ⟨c.from s, 32⟩) :
    (execute (c.code n) s).mem = writeWords s.mem (c.to s) (c.word s) n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    have kept := ih (by omega)
    rw [Copy32.code, execute_append, c.one _ k dst]
    let mid := execute (c.code k) s
    have d : c.to mid = c.to s := congrArg (· + _) (c.regKept s k _ dst)
    have f : c.from mid = c.from s := congrArg (· + _) (c.regKept s k _ src)
    have w : c.word mid k = c.word s k := by
      unfold Copy32.word
      rw [f, show mid.mem = _ from kept]
      apply read64_eq_of_cells
      intro j
      apply writeWords_outside
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      have hit := caller_region_contains_offset ⟨c.from s, 32⟩ source (8 * k + j.val) (by
        change 8 * k + j.val < 32
        have bound := j.isLt
        omega)
      have away := caller_outside_delta ⟨c.to s, 32⟩ target _ (fun h => apart _ ⟨h, hit⟩)
      exact Nat.le_trans (by change 8 * k ≤ 32; omega) away
    rw [show (execute (c.code k) s).mem = mid.mem from rfl, show mid.mem = _ from kept, d, w]
    rfl

def copyR : Copy32 := ⟨18, 2, 0, 480, 4, 2⟩
def copyA : Copy32 := ⟨8, 2, 0, 512, 4, 4⟩
def copyX : Copy32 := ⟨2, 2, 0, 256, 2, 2⟩
def copyT : Copy32 := ⟨2, 2, 0, 352, 2, 2⟩

set_option maxRecDepth 16000 in
theorem copy_blocks :
    (parcels 43 16).mapM Crypto.Poly1305.RISCV64.decodeChunk = some (copyR.code 4 ++ copyA.code 4) ∧
    copyX.code 4 = copyFieldCode 256 ∧ copyT.code 4 = copyFieldCode 352 := by
  decide +kernel

end Crypto.Ed25519.Verify.RISCV64
