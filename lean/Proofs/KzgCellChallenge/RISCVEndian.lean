import Proofs.KzgCellChallenge.RISCVCopyReplay
import Proofs.KzgCellChallenge.Endian

namespace Crypto.Kzg.CellChallenge.RISCV64

open Crypto.RISCV64 (CPU Instruction Reg Addr Width CPU.advance CPU.put CPU.write)
open Crypto.Poly1305.RISCV64 (Op execute checkFragment)
open EthLib.Base.ByteOrder (toBE)

inductive EndianSite
  | commitments | cells | commitmentIndex | cellIndex

def EndianSite.offset : EndianSite → Nat
  | .commitments => 126
  | .cells => 190
  | .commitmentIndex => 322
  | .cellIndex => 396

def EndianSite.source : EndianSite → Reg
  | .commitments => 20
  | .cells => 21
  | _ => 14

def EndianSite.dest : EndianSite → Reg
  | .commitments | .cells => 19
  | _ => 22

def EndianSite.disp : EndianSite → Nat
  | .commitments => 56
  | .cells => 64
  | .commitmentIndex => 0
  | .cellIndex => 8

def storeOctet (source dest : Reg) (disp index : Nat) : List Op :=
  [liftInstruction ⟨.srli 5 source (BitVec.ofNat 6 (8 * (7 - index))), 4⟩,
   liftInstruction ⟨.store .byte 5 dest (BitVec.ofNat 64 (disp + index)), 4⟩]

def endianCode (site : EndianSite) : List Op :=
  (List.range 8).flatMap (storeOctet site.source site.dest site.disp)

theorem exact_endian (image : Image) (site : EndianSite) :
    checkFragment image.chunks site.offset (endianCode site) = true := by
  cases image <;> cases site <;> decide +kernel

def storeBytes (mem : Arm64.Memory) (base value : Addr) (n : Nat) : Arm64.Memory :=
  match n with
  | 0 => mem
  | i + 1 => (storeBytes mem base value i).write8 (base + BitVec.ofNat 64 i)
      ((value >>> (8 * (7 - i))).extractLsb' 0 8)

def endianState (site : EndianSite) (s : CPU) : CPU :=
  ((s.advance 64).put 5#5 (s.reg site.source)).write
    (storeBytes s.mem (s.reg site.dest + BitVec.ofNat 64 site.disp) (s.reg site.source) 8)

theorem store_octet_effect (s : CPU) (src dst : Reg) (disp i : Nat) (within : i < 8)
    (dest : dst ≠ 5#5) :
    execute (storeOctet src dst disp i) s =
      let value := s.reg src >>> (8 * (7 - i))
      let addr := s.reg dst + BitVec.ofNat 64 (disp + i)
      ((s.advance 8).put 5#5 value).write (s.mem.write8 addr (value.extractLsb' 0 8)) := by
  simp only [storeOctet, execute, List.foldl_cons, List.foldl_nil, liftInstruction, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, Width.store]
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have preserve (r : Reg) (away : r ≠ 5#5) :
      ((s.advance 4).put 5#5 (s.reg src >>> (8 * (7 - i)))).reg r = s.reg r := by
    rw [Crypto.RISCV64.reg_put]
    by_cases zero : r = (0 : Reg)
    · subst r
      rw [if_pos (show (0 : Reg) = 0 from rfl)]
      exact (Crypto.RISCV64.reg_zero s).symm
    · rw [if_neg zero, if_neg away, Crypto.RISCV64.reg_advance]
  let value := s.reg src >>> (8 * (7 - i))
  let mid := (s.advance 4).put 5#5 value
  change (mid.advance 4).write (mid.mem.write8 (mid.reg dst + BitVec.ofNat 64 (disp + i))
      (BitVec.setWidth 8 (mid.reg 5#5))) = _
  have address : mid.reg dst = s.reg dst := preserve dst dest
  rw [address]
  have scratch : ((s.advance 4).put 5#5 (s.reg src >>> (8 * (7 - i)))).reg 5#5 =
      s.reg src >>> (8 * (7 - i)) := by
    rw [Crypto.RISCV64.reg_put]
    simp (config := {decide := true})
  have temp : mid.reg 5#5 = value := scratch
  rw [temp, BitVec.setWidth_eq_extractLsb' (by decide : 8 ≤ 64)]
  simp [mid, value, CPU.advance, CPU.put, CPU.write, BitVec.add_assoc]

def endianPrefix (site : EndianSite) (s : CPU) (n : Nat) : CPU :=
  let mem := storeBytes s.mem (s.reg site.dest + BitVec.ofNat 64 site.disp) (s.reg site.source) n
  let advanced := s.advance (8 * n)
  match n with
  | 0 => s
  | i + 1 => (advanced.put 5#5 (s.reg site.source >>> (8 * (7 - i)))).write mem

set_option maxRecDepth 8192 in
theorem endian_prefix (site : EndianSite) (s : CPU) (n : Nat) (fits : n ≤ 8) :
    execute ((List.range n).flatMap (storeOctet site.source site.dest site.disp)) s =
      endianPrefix site s n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      Crypto.Poly1305.RISCV64.execute_append, ih (by omega),
      store_octet_effect _ _ _ _ _ (by omega) (by cases site <;> decide)]
    have src : (endianPrefix site s n).reg site.source = s.reg site.source := by
      cases n <;> cases site <;>
        simp (config := {decide := true}) [endianPrefix, EndianSite.source, EndianSite.dest,
          Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]
    have dst : (endianPrefix site s n).reg site.dest = s.reg site.dest := by
      cases n <;> cases site <;>
        simp (config := {decide := true}) [endianPrefix, EndianSite.source, EndianSite.dest,
          Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, Crypto.RISCV64.reg_write]
    rw [src, dst, BitVec.ofNat_add site.disp n, ← BitVec.add_assoc]
    cases n <;>
      simp (config := {decide := true}) [endianPrefix, storeBytes, CPU.advance, CPU.put, CPU.write,
        Nat.mul_succ, BitVec.ofNat_add, BitVec.add_assoc, Vector.set_set]
    all_goals try rfl

theorem endian_effect (site : EndianSite) (s : CPU) : execute (endianCode site) s = endianState site s := by
  rw [endianCode, endian_prefix _ _ _ (by decide)]
  rfl

private theorem shift_octet (word : Addr) (i : Fin 8) :
    ((word >>> (8 * (7 - i.val))).extractLsb' 0 8) =
      ((toBE 8 word.toNat)[i.val]'i.isLt).toBitVec := by
  rw [← word_big_endian word i, Crypto.ARM64.Imported.rev64_byte]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.extractLsb'_toNat, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow,
    Nat.zero_add, Nat.pow_zero, Nat.div_one]

theorem stored_octet (mem : Arm64.Memory) (base word : Addr) (n : Nat) (fits : n ≤ 8)
    (i : Fin n) :
    (storeBytes mem base word n).read8 (base + BitVec.ofNat 64 i.val) =
      ((toBE 8 word.toNat)[i.val]'(by have := i.isLt; omega)).toBitVec := by
  induction n with
  | zero => exact (Nat.not_lt_zero _ i.isLt).elim
  | succ n ih =>
    rw [storeBytes, Crypto.ARM64.Imported.read8_write8]
    by_cases last : i.val = n
    · have hit : base + BitVec.ofNat 64 i.val = base + BitVec.ofNat 64 n := by rw [last]
      simp only [hit, if_true]
      have byte := shift_octet word ⟨i.val, by have := i.isLt; omega⟩
      simpa only [last] using byte
    · have away : base + BitVec.ofNat 64 i.val ≠ base + BitVec.ofNat 64 n := by
        intro hit
        have eq := congrArg (fun p => (p - base).toNat) hit
        change ((base + BitVec.ofNat 64 i.val - base).toNat) = (base + BitVec.ofNat 64 n - base).toNat at eq
        rw [Crypto.ARM64.Imported.address_delta, Crypto.ARM64.Imported.address_delta,
          BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega),
          Nat.mod_eq_of_lt (by omega)] at eq
        exact last eq
      simp only [if_neg away, if_neg (Ne.symm away)]
      exact ih (by omega) ⟨i.val, by have := i.isLt; omega⟩

theorem stored_reverse (m : Arm64.Memory) (base word : Addr) :
    storeBytes m base word 8 = m.write64 base (Arm64.rev64 word) := by
  have part (i : Fin 8) :
      ((word >>> (8 * (7 - i.val))).extractLsb' 0 8) =
        (Arm64.rev64 word).extractLsb' (8 * i.val) 8 :=
    (shift_octet word i).trans (word_big_endian word i).symm
  have p0 : ((word >>> (56 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 0 8 := part 0
  have p1 : ((word >>> (48 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 8 8 := part 1
  have p2 : ((word >>> (40 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 16 8 := part 2
  have p3 : ((word >>> (32 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 24 8 := part 3
  have p4 : ((word >>> (24 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 32 8 := part 4
  have p5 : ((word >>> (16 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 40 8 := part 5
  have p6 : ((word >>> (8 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 48 8 := part 6
  have p7 : ((word >>> (0 : Nat)).extractLsb' 0 8) = (Arm64.rev64 word).extractLsb' 56 8 := part 7
  simp only [storeBytes, Arm64.Memory.write64]
  change (((((((m.write8 (base + 0#64) ((word >>> (56 : Nat)).extractLsb' 0 8)).write8
    (base + 1#64) ((word >>> (48 : Nat)).extractLsb' 0 8)).write8 (base + 2#64) ((word >>> (40 : Nat)).extractLsb' 0 8)).write8
    (base + 3#64) ((word >>> (32 : Nat)).extractLsb' 0 8)).write8 (base + 4#64) ((word >>> (24 : Nat)).extractLsb' 0 8)).write8
    (base + 5#64) ((word >>> (16 : Nat)).extractLsb' 0 8)).write8 (base + 6#64) ((word >>> (8 : Nat)).extractLsb' 0 8)).write8
    (base + 7#64) ((word >>> (0 : Nat)).extractLsb' 0 8) = _
  rw [p0, p1, p2, p3, p4, p5, p6, p7]

end Crypto.Kzg.CellChallenge.RISCV64
