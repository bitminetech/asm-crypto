import Proofs.Secp256k1PointAdd.RISCVFrame
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

structure CopyLayout where
  fromReg : Reg
  toReg : Reg
  fromOffset : Nat
  toOffset : Nat
  loadWidth : Nat
  storeWidth : Nat
  notSource : fromReg ≠ 5#5
  notTarget : toReg ≠ 5#5

def copyIn : CopyLayout := ⟨10, 2, 0, 0, 4, 2, by decide, by decide⟩
def copySecond : CopyLayout := ⟨11, 2, 0, 96, 4, 2, by decide, by decide⟩
def copyOut : CopyLayout := ⟨2, 9, 192, 0, 2, 4, by decide, by decide⟩

def source (shape : CopyLayout) (s : CPU) : Region :=
  ⟨s.reg shape.fromReg + BitVec.ofNat 64 shape.fromOffset, 96⟩

def destination (shape : CopyLayout) (s : CPU) : Region :=
  ⟨s.reg shape.toReg + BitVec.ofNat 64 shape.toOffset, 96⟩

def copies (shape : CopyLayout) (n : Nat) : List Op :=
  (List.range n).flatMap fun i =>
    copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * i) (shape.fromOffset + 8 * i)
      shape.loadWidth shape.storeWidth

theorem input_copy_shape : copies copyIn 12 = firstCopies := by decide +kernel
theorem second_copy_shape : copies copySecond 12 = secondCopies := by decide +kernel
theorem output_copy_shape : copies copyOut 12 = outputCopies := by decide +kernel

structure Copied (shape : CopyLayout) (s t : CPU) (n : Nat) : Prop where
  memory : t.mem = writeWords s.mem (destination shape s).base
    (fun i => s.mem.read64 ((source shape s).base + BitVec.ofNat 64 (8 * i))) n
  registers : ∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r
  pc : t.pc = s.pc + BitVec.ofNat 64 ((shape.loadWidth + shape.storeWidth) * n)

private theorem copyWord_effect (shape : CopyLayout) (s : CPU) (i : Nat) :
    let t := execute (copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * i)
      (shape.fromOffset + 8 * i) shape.loadWidth shape.storeWidth) s
    t.mem = s.mem.write64 ((destination shape s).base + BitVec.ofNat 64 (8 * i))
      (s.mem.read64 ((source shape s).base + BitVec.ofNat 64 (8 * i))) ∧
    (∀ r : Reg, r ≠ 5#5 → t.reg r = s.reg r) ∧
    t.pc = s.pc + BitVec.ofNat 64 (shape.loadWidth + shape.storeWidth) := by
  have notTarget := shape.notTarget
  have zero (r : Reg) : (if r = 0#5 then 0#64 else s.reg r) = s.reg r := by
    by_cases h : r = 0#5
    · subst r
      exact (if_pos rfl).trans (Crypto.RISCV64.reg_zero _).symm
    · exact if_neg h
  simp [copyWord, execute, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, source, destination,
    notTarget, zero, BitVec.ofNat_add, BitVec.add_assoc, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store]
  intro r away
  simpa only [if_neg away] using zero r

theorem copy_prefix (shape : CopyLayout) (s : CPU) (n : Nat) (fits : n ≤ 12)
    (src : (source shape s).Valid) (dst : (destination shape s).Valid)
    (apart : (destination shape s).Disjoint (source shape s)) :
    Copied shape s (execute (copies shape n) s) n := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl, by simp [copies, execute]⟩
  | succ n ih =>
    have first := ih (by omega)
    let a := execute (copies shape n) s
    let b := execute (copyWord shape.toReg shape.fromReg (shape.toOffset + 8 * n)
      (shape.fromOffset + 8 * n) shape.loadWidth shape.storeWidth) a
    have beforeFrom : source shape a = source shape s := by
      unfold source
      have h : a.reg shape.fromReg = s.reg shape.fromReg := first.registers _ shape.notSource
      rw [h]
    have beforeTo : destination shape a = destination shape s := by
      unfold destination
      have h : a.reg shape.toReg = s.reg shape.toReg := first.registers _ shape.notTarget
      rw [h]
    have last := copyWord_effect shape a n
    have same : a.mem.read64 ((source shape s).base + BitVec.ofNat 64 (8 * n)) =
        s.mem.read64 ((source shape s).base + BitVec.ofNat 64 (8 * n)) := by
      rw [first.memory]
      apply read64_eq_of_cells
      intro j
      have inside : (source shape s).Contains
          ((source shape s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val) := by
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ src _ (by change 8 * n + j.val < 96; omega)
      have outside : ¬(destination shape s).Contains
          ((source shape s).base + BitVec.ofNat 64 (8 * n) + BitVec.ofNat 64 j.val) :=
        fun hit => apart _ ⟨hit, inside⟩
      have dist := caller_outside_delta _ dst _ outside
      change 96 ≤ _ at dist
      exact writeWords_outside _ _ _ n _ (by omega)
    have composed : execute (copies shape (n + 1)) s = b := by
      rw [copies, List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, execute_append]
      rfl
    rw [composed]
    refine ⟨?_, fun r h => (last.2.1 r h).trans (first.registers r h), ?_⟩
    · change b.mem = _
      rw [last.1, beforeFrom, beforeTo, same, first.memory]
      rfl
    · change b.pc = _
      rw [last.2.2, first.pc, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]

theorem copied_outside {shape : CopyLayout} {s t : CPU} (copy : Copied shape s t 12)
    (valid : (destination shape s).Valid) {p : Addr} (outside : ¬(destination shape s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  rw [copy.memory]
  exact writeWords_outside _ _ _ 12 p (caller_outside_delta _ valid p outside)

theorem copied_word (shape : CopyLayout) (s t : CPU) {n : Nat} (copy : Copied shape s t n)
    (i : Nat) (within : i < n) (fits : n ≤ 12) :
    t.mem.read64 ((destination shape t).base + BitVec.ofNat 64 (8 * i)) =
      s.mem.read64 ((source shape s).base + BitVec.ofNat 64 (8 * i)) := by
  have target : destination shape t = destination shape s := by simp [destination, copy.registers _ shape.notTarget]
  rw [target, copy.memory]
  exact writeWords_word _ _ _ n i within (by omega)

theorem copied_limbs (shape : CopyLayout) (s t : CPU) (copy : Copied shape s t 12) (i : Fin 3) :
    readLimbs t.mem ((destination shape t).base + BitVec.ofNat 64 (32 * i.val)) =
      readLimbs s.mem ((source shape s).base + BitVec.ofNat 64 (32 * i.val)) := by
  have fits (j : Nat) (limb : j < 4) : 4 * i.val + j < 12 := by omega
  have word (j : Nat) (limb : j < 4) :=
    copied_word shape s t copy (4 * i.val + j) (fits j limb) (by decide)
  have offset (j : Nat) : 8 * (4 * i.val + j) = 32 * i.val + 8 * j := by omega
  have first := word 0 (by decide)
  have second := word 1 (by decide)
  have third := word 2 (by decide)
  have fourth := word 3 (by decide)
  rw [offset] at first second third fourth
  unfold readLimbs
  simp only [Nat.mul_zero, Nat.add_zero] at first
  rw [first]
  have secondOff : BitVec.ofNat 64 (32 * i.val + 8 * 1) =
      BitVec.ofNat 64 (32 * i.val) + 8#64 := by rw [BitVec.ofNat_add]
  have thirdOff : BitVec.ofNat 64 (32 * i.val + 8 * 2) =
      BitVec.ofNat 64 (32 * i.val) + 16#64 := by rw [BitVec.ofNat_add]
  have fourthOff : BitVec.ofNat 64 (32 * i.val + 8 * 3) =
      BitVec.ofNat 64 (32 * i.val) + 24#64 := by rw [BitVec.ofNat_add]
  rw [secondOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at second
  rw [thirdOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at third
  rw [fourthOff, ← BitVec.add_assoc, ← BitVec.add_assoc] at fourth
  rw [second, third, fourth]

end Crypto.Secp256k1.PointAdd.RISCV64
