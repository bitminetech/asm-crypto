import Proofs.BlsFpFromBytes64.RISCVDecode
import Proofs.BlsFpFromBytes64.RISCVInvocation

namespace Crypto.BlsFpFromBytes64.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.Kzg.FrFromDigest (decodeWord)
open AES128GHASH.RV64 (load_be_keeps)

theorem read_limb_keeps (s : CPU) (i : Fin 8) (reg : Reg) (dest : reg ≠ 5) (temp : reg ≠ 6) :
    (execute (readLimb i) s).reg reg = s.reg reg := by
  have shape : (readLimb i).map Lift = AES128GHASH.RV64.loadBE 5 18 6 (BitVec.ofNat 64 (sourceOffset i)) := by
    fin_cases i <;> decide +kernel
  have stable := load_be_keeps s 5 18 6 reg (BitVec.ofNat 64 (sourceOffset i)) dest temp
  rwa [← shape, lift_run] at stable

def stagedLimb (s : CPU) (i : Nat) : CPU :=
  let decoded := execute (readLimb i) s
  { decoded with
    mem := s.mem.write64 (s.reg 2 + BitVec.ofNat 64 (8 * i))
      (decodeWord s.mem (s.reg 18 + BitVec.ofNat 64 (sourceOffset i)))
    pc := s.pc + 76#64 }

theorem limb_effect (s : CPU) (i : Fin 8) : execute (loadLimb i) s = stagedLimb s i := by
  have loaded := read_limb_effect s i
  have stack := read_limb_keeps s i 2 (by decide) (by decide)
  rw [load_limb_shape, execute_append]
  change {(execute (readLimb i) s) with
    pc := (execute (readLimb i) s).pc + 2#64
    mem := (execute (readLimb i) s).mem.write64
      ((execute (readLimb i) s).reg 2 + BitVec.ofNat 64 (8 * i)) ((execute (readLimb i) s).reg 5)} = _
  rw [loaded.pc, loaded.memory, stack, loaded.word, BitVec.add_assoc]
  rfl

attribute [local irreducible] execute in
theorem staged_register (s : CPU) (i : Fin 8) (reg : Reg) (dest : reg ≠ 5) (temp : reg ≠ 6) :
    (stagedLimb s i).reg reg = s.reg reg := by
  simpa only [stagedLimb, Crypto.RISCV64.CPU.reg] using read_limb_keeps s i reg dest temp

def operandsAfter (s : CPU) (n : Nat) : CPU := (List.range n).foldl stagedLimb s

theorem advance_operands (s : CPU) (n : Nat) :
    operandsAfter s (n + 1) = stagedLimb (operandsAfter s n) n := by
  rw [operandsAfter, List.range_succ, List.foldl_append]
  rfl

theorem load_operands (s : CPU) (n : Nat) (fits : n ≤ 8) :
    execute ((List.range n).flatMap loadLimb) s = operandsAfter s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      execute_append, ih (by omega), advance_operands]
    exact limb_effect _ ⟨n, by omega⟩

theorem operands_register (s : CPU) (n : Nat) (fits : n ≤ 8) (reg : Reg) (dest : reg ≠ 5) (temp : reg ≠ 6) :
    (operandsAfter s n).reg reg = s.reg reg := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_operands]
    exact (staged_register _ ⟨n, by omega⟩ reg dest temp).trans (ih (by omega))

structure LoadWindow (s : CPU) : Prop where
  input : (⟨s.reg 18, 64⟩ : Region).Valid
  localArea : (⟨s.reg 2, 96⟩ : Region).Valid
  separate : (⟨s.reg 2, 96⟩ : Region).Disjoint ⟨s.reg 18, 64⟩

theorem operand_memory (s : CPU) (window : LoadWindow s) (n : Nat) (count : n ≤ 8) :
    (operandsAfter s n).mem = encodedLocals s.mem (s.reg 18) (s.reg 2) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [advance_operands]
    have previous := ih (by omega)
    change ((operandsAfter s n).mem.write64 ((operandsAfter s n).reg 2 + BitVec.ofNat 64 (8 * n))
      (decodeWord (operandsAfter s n).mem ((operandsAfter s n).reg 18 + BitVec.ofNat 64 (sourceOffset n)))) = _
    rw [previous, operands_register _ _ (by omega) 2 (by decide) (by decide),
      operands_register _ _ (by omega) 18 (by decide) (by decide)]
    rw [encoded_reads_source _ _ _ window.input window.localArea window.separate n (sourceOffset n)
      (by omega) (by unfold sourceOffset; omega)]
    simp only [encodedLocals, Crypto.HMACSHA256.ARM64.writeWords, limbWord, sourceOffset,
      if_pos (show n < 8 by omega)]

end Crypto.BlsFpFromBytes64.RISCV64
