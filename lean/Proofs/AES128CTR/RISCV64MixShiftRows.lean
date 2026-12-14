import Proofs.AES128CTR.RISCV64MixMasks
import Proofs.AES128CTR.Mix

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Reg)
open Crypto.Keccak256 (byteLength)

private def scalar (op : Crypto.RISCV64.Op) : Op := .core (Crypto.Poly1305.RISCV64.scalar op 4)

def mixPlaneAddress (s : CPU) : BitVec 64 := s.reg 10#5 + s.reg 5#5

def shiftRowsStart : List Op :=
  [scalar (.add 28 10 5), scalar (.load .double 6 28 0), scalar (.and 7 6 9)]

private def rowMask (i : Fin 6) : Fin 11 := ⟨i.val, by have := i.isLt; omega⟩
private def rowShift (i : Fin 6) : BitVec 6 := (#v[4#6, 12#6, 8#6, 8#6, 12#6, 4#6]).get i
private def rowShiftLeft (i : Fin 6) : Bool := i.val % 2 = 1

def shiftRowsTerm (i : Fin 6) : List Op :=
  [scalar (if rowShiftLeft i then .slli 28 6 (rowShift i) else .srli 28 6 (rowShift i)),
    scalar (.and 28 28 (mixMaskRegister (rowMask i))), scalar (.or 7 7 28)]

def shiftRowsCode : List Op := shiftRowsStart ++ (List.finRange 6).flatMap shiftRowsTerm

set_option maxRecDepth 8192 in
theorem shift_rows_code_bound :
    byteLength ((mixInstructions.drop 1).take 85) = 0xf6 ∧
    (((mixInstructions.drop 1).drop 85).take 21).mapM decodeChunk = some shiftRowsCode := by
  decide +kernel

def rowTermValue (input : BitVec 64) (i : Fin 6) : BitVec 64 :=
  (if rowShiftLeft i then input <<< (rowShift i).toNat else input >>> (rowShift i).toNat) &&& mixMaskValue (rowMask i)

def keptShiftRegister (r : Reg) : Prop := r ≠ 6#5 ∧ r ≠ 7#5 ∧ r ≠ 28#5

structure MixRowRegisters (s out : CPU) : Prop where
  regs : ∀ r, keptShiftRegister r → out.reg r = s.reg r
  mem : out.mem = s.mem

theorem MixRowRegisters.trans {a b c : CPU} (x : MixRowRegisters a b) (y : MixRowRegisters b c) : MixRowRegisters a c :=
  ⟨fun r outside => (y.regs r outside).trans (x.regs r outside), y.mem.trans x.mem⟩

private theorem core_mask_kept (s out : CPU) (frame : MixRowRegisters s out) (masks : MixMasks s) : MixMasks out := by
  refine ⟨fun i => (frame.regs _ ?_).trans (masks.values i)⟩
  unfold keptShiftRegister
  fin_cases i <;> decide +kernel

private theorem shift_rows_start_effect (s : CPU) (masks : MixMasks s) :
    let out := runDecoded shiftRowsStart s
    out.reg 6#5 = s.mem.read64 (mixPlaneAddress s) ∧
    out.reg 7#5 = s.mem.read64 (mixPlaneAddress s) &&& 0x1111111111111111#64 ∧
    MixRowRegisters s out ∧ out.pc = s.pc + 12#64 := by
  have mask : s.reg 9#5 = 0x1111111111111111#64 := masks.values 6
  have stable (r : Reg) (outside : keptShiftRegister r) : (runDecoded shiftRowsStart s).reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r
      rfl
    · obtain ⟨one, two, three⟩ := outside
      simp [shiftRowsStart, runDecoded, scalar, Op.step, Crypto.Poly1305.RISCV64.scalar,
        Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
        Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, zero, one, two, three]
  refine ⟨?_, ?_, ⟨stable, rfl⟩, ?_⟩
  all_goals simp (config := {decide := true}) [shiftRowsStart, runDecoded, scalar, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
    mixPlaneAddress, mask, BitVec.add_assoc]

private theorem shift_rows_term_effect (s : CPU) (i : Fin 6) (masks : MixMasks s) :
    let out := runDecoded (shiftRowsTerm i) s
    out.reg 7#5 = s.reg 7#5 ||| rowTermValue (s.reg 6#5) i ∧
    out.reg 6#5 = s.reg 6#5 ∧ MixRowRegisters s out ∧ out.pc = s.pc + 12#64 := by
  have stable (r : Reg) (outside : keptShiftRegister r) : (runDecoded (shiftRowsTerm i) s).reg r = s.reg r := by
    by_cases zero : r = 0#5
    · subst r
      fin_cases i <;> rfl
    · obtain ⟨_, fromValue, fromScratch⟩ := outside
      fin_cases i <;>
        simp (config := {decide := true}) [shiftRowsTerm, runDecoded, scalar, Op.step,
          Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put,
          zero, fromValue, fromScratch]
  refine ⟨?_, ?_, ⟨stable, ?_⟩, ?_⟩
  all_goals
    fin_cases i <;>
      simp (config := {decide := true}) [shiftRowsTerm, rowTermValue, rowMask, rowShift, runDecoded,
        scalar, Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
        Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
        BitVec.add_assoc, Vector.get]
  all_goals rw [masks.values]

private theorem shift_rows_terms_effect (s : CPU) (terms : List (Fin 6)) (masks : MixMasks s) :
    let out := runDecoded (terms.flatMap shiftRowsTerm) s
    out.reg 7#5 = terms.foldl (fun result i => result ||| rowTermValue (s.reg 6#5) i) (s.reg 7#5) ∧
    out.reg 6#5 = s.reg 6#5 ∧ MixRowRegisters s out ∧ out.pc = s.pc + BitVec.ofNat 64 (12 * terms.length) := by
  induction terms generalizing s with
  | nil => exact ⟨rfl, rfl, ⟨fun _ _ => rfl, rfl⟩, (BitVec.add_zero _).symm⟩
  | cons i tail ih =>
    let next := runDecoded (shiftRowsTerm i) s
    obtain ⟨value, input, frame, pc⟩ := shift_rows_term_effect s i masks
    obtain ⟨values, keptInput, kept, cursor⟩ := ih next (core_mask_kept _ _ frame masks)
    simp only [List.flatMap_cons, List.length_cons, run_append, List.foldl_cons]
    refine ⟨?_, keptInput.trans input, frame.trans kept, ?_⟩
    · rw [values]
      change _ = tail.foldl _ _
      rw [value, input]
    · rw [cursor, pc, Nat.mul_succ, Nat.add_comm (12 * tail.length), BitVec.ofNat_add, BitVec.add_assoc]

set_option maxRecDepth 8192 in
theorem shift_rows_effect (s : CPU) (masks : MixMasks s) :
    let out := runDecoded shiftRowsCode s
    out.reg 7#5 = shiftRowsPlane (s.mem.read64 (mixPlaneAddress s)) ∧
    MixRowRegisters s out ∧ out.pc = s.pc + 84#64 := by
  let start := runDecoded shiftRowsStart s
  obtain ⟨input, initial, frame, atStart⟩ := shift_rows_start_effect s masks
  obtain ⟨result, _, registers, cursor⟩ := shift_rows_terms_effect start (List.finRange 6) (core_mask_kept _ _ frame masks)
  simp only [shiftRowsCode, run_append]
  refine ⟨?_, frame.trans registers, ?_⟩
  · rw [result, initial, input]
    rfl
  · rw [cursor, atStart, List.length_finRange, BitVec.add_assoc]
    rfl

end Crypto.AES128CTR.RISCV64
