import Proofs.SHA512Update.RISCV64Front

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Branch Instruction Width)
open Crypto.RISCV64.SailPort (validPoly)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside byte128_address_inj address_delta read8_of_cell)

def unalignedByte : List Op :=
  [scalar (.load .byte 28 9 0#64) 4, scalar (.store .byte 28 7 0#64) 4,
    scalar (.addi 9 9 1#64) 2, scalar (.addi 7 7 1#64) 2,
    scalar (.addi 5 5 (-1#64)) 2, scalar (.branch .ne 5 0 (-14#64)) 4]

def unalignedByteImage := (update.drop 85).take 6

theorem unaligned_checked : checkFragment unalignedByteImage 0 unalignedByte = true ∧
    (unalignedByteImage.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel

def unalignedStep (s : CPU) : CPU :=
  let byte := s.mem.read8 (s.reg 9#5)
  let next := (((s.put 28#5 (byte.zeroExtend 64)).put 9#5 (s.reg 9#5 + 1#64)).put
    7#5 (s.reg 7#5 + 1#64)).put 5#5 (s.reg 5#5 - 1#64)
  {next with
    mem := s.mem.write8 (s.reg 7#5) byte
    pc := s.pc + (if s.reg 5#5 = 1#64 then 18#64 else 0#64)}

private theorem decrement_zero (w : Addr) : w + 18446744073709551615#64 = 0#64 ↔ w = 1#64 := by bv_omega

theorem unaligned_byte_effect (s : CPU) : execute unalignedByte s = unalignedStep s := by
  by_cases last : s.regs[5] = 1#64 <;>
    simp (config := {decide := true}) [unalignedStep, unalignedByte, execute, scalar, Op.step,
      Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
      Branch.taken, CPU.advance, CPU.put, CPU.write, CPU.reg, Width.load, Width.store,
      BitVec.sub_eq_add_neg, BitVec.add_assoc,
      decrement_zero, last]

def unalignedPrefix (s : CPU) : Nat → CPU
  | 0 => s
  | n + 1 => execute unalignedByte (unalignedPrefix s n)

structure UnalignedCopy (s out : CPU) (n : Nat) : Prop where
  cursor : out.pc = s.pc + (if n = 128 then 18#64 else 0#64)
  count : out.reg 5#5 = BitVec.ofNat 64 (128 - n)
  source : out.reg 9#5 = s.reg 9#5 + BitVec.ofNat 64 n
  dest : out.reg 7#5 = s.reg 7#5 + BitVec.ofNat 64 n
  copied : ∀ i < n, out.mem.read8 (s.reg 7#5 + BitVec.ofNat 64 i) =
    s.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 i)
  outside : ∀ p, n ≤ (p - s.reg 7#5).toNat → out.mem.cells p = s.mem.cells p
  regs : ∀ r : Reg, r ≠ 5#5 → r ≠ 7#5 → r ≠ 9#5 → r ≠ 28#5 → out.reg r = s.reg r

private theorem step_keeps (s : CPU) (r : Reg)
    (count : r ≠ 5#5) (dest : r ≠ 7#5) (source : r ≠ 9#5) (byte : r ≠ 28#5) :
    (unalignedStep s).reg r = s.reg r := by
  change ((((s.put 28#5 _).put 9#5 _).put 7#5 _).put 5#5 _).reg r = _
  rw [Crypto.RISCV64.reg_put, if_neg count, Crypto.RISCV64.reg_put, if_neg dest,
    Crypto.RISCV64.reg_put, if_neg source, Crypto.RISCV64.reg_put, if_neg byte]
  by_cases zero : r = 0#5
  · subst r
    exact (Crypto.RISCV64.reg_zero s).symm
  · simp only [if_neg (show r ≠ 0 from zero)]

theorem unaligned_prefix_effect (s : CPU) (count : s.reg 5#5 = 128#64)
    (disjoint : ∀ i < 128, 128 ≤ (s.reg 9#5 + BitVec.ofNat 64 i - s.reg 7#5).toNat)
    (n : Nat) (bound : n ≤ 128) :
    UnalignedCopy s (unalignedPrefix s n) n := by
  have arithmetic : ∀ k : Fin 128,
      (BitVec.ofNat 64 (128 - k.val) = 1#64 ↔ k.val + 1 = 128) ∧
      BitVec.ofNat 64 (128 - k.val) - 1#64 = BitVec.ofNat 64 (128 - (k.val + 1)) := by decide +kernel
  induction n with
  | zero =>
    refine ⟨by simp [unalignedPrefix], count, ?_, ?_, fun _ impossible => by omega,
      fun _ _ => rfl, fun _ _ _ _ _ => rfl⟩
    all_goals simp [unalignedPrefix]
  | succ n ih =>
    let mid := unalignedPrefix s n
    have kept := ih (by omega)
    have arith := arithmetic ⟨n, by omega⟩
    change UnalignedCopy s (execute unalignedByte mid) (n + 1)
    rw [unaligned_byte_effect mid]
    have mem : (unalignedStep mid).mem = mid.mem.write8 (s.reg 7#5 + BitVec.ofNat 64 n)
        (mid.mem.read8 (s.reg 9#5 + BitVec.ofNat 64 n)) := by
      change mid.mem.write8 (mid.reg 7#5) (mid.mem.read8 (mid.reg 9#5)) = _
      rw [show mid.reg 7#5 = _ from kept.dest, show mid.reg 9#5 = _ from kept.source]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun r a b c d => (step_keeps mid r a b c d).trans (kept.regs r a b c d)⟩
    · have pc : mid.pc = s.pc := by
        simpa only [if_neg (by omega : n ≠ 128), BitVec.add_zero] using kept.cursor
      have last : mid.reg 5#5 = 1#64 ↔ n + 1 = 128 := (congrArg (· = 1#64) kept.count).to_iff.trans arith.1
      change mid.pc + (if mid.reg 5#5 = 1#64 then 18#64 else 0#64) = _
      simp only [pc, last]
    · have updateCount : (unalignedStep mid).reg 5#5 = mid.reg 5#5 - 1#64 := by
        simp (config := {decide := true}) [unalignedStep, CPU.reg, CPU.put]
      rw [updateCount, show mid.reg 5#5 = _ from kept.count]
      exact arith.2
    · have src : (unalignedStep mid).reg 9#5 = mid.reg 9#5 + 1#64 := by
        simp (config := {decide := true}) [unalignedStep, CPU.reg, CPU.put]
      rw [src, show mid.reg 9#5 = _ from kept.source, BitVec.add_assoc, BitVec.ofNat_add]
    · have dst : (unalignedStep mid).reg 7#5 = mid.reg 7#5 + 1#64 := by
        simp (config := {decide := true}) [unalignedStep, CPU.reg, CPU.put]
      rw [dst, show mid.reg 7#5 = _ from kept.dest, BitVec.add_assoc, BitVec.ofNat_add]
    · intro i hi
      rw [mem, read8_write8]
      by_cases last : i = n
      · subst i
        rw [if_pos rfl]
        exact read8_of_cell _ (kept.outside _ ((by omega : n ≤ 128).trans (disjoint _ (by omega))))
      · have distinct : s.reg 7#5 + BitVec.ofNat 64 i ≠ s.reg 7#5 + BitVec.ofNat 64 n :=
          fun equal => last ((byte128_address_inj (s.reg 7#5) ⟨i, by omega⟩ ⟨n, by omega⟩).mp equal)
        rw [if_neg distinct]
        exact kept.copied i (by omega)
    · intro p outside
      have distinct : p ≠ s.reg 7#5 + BitVec.ofNat 64 n := by
        intro eq
        rw [eq, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : n < 2 ^ 64)] at outside
        omega
      rw [mem]
      exact (cells_write8_outside _ _ _ _ distinct).trans (kept.outside p (by omega))

end Crypto.SHA512Update.RISCV64
