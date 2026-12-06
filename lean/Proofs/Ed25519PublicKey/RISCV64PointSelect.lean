import Proofs.Ed25519PublicKey.RISCV64PointCalls
import Proofs.Ed25519PublicKey.ScalarSchedule

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Instruction Branch)
open Crypto.Poly1305.RISCV64 (Op execute execute_append decodeChunk)
open Crypto.SHA512Block.RISCV64 (scalar)
open Crypto.Ed25519.PublicKey (xorMaskSelect)

def pointSelectWord : List Op :=
  [scalar (.load .double 29 7 0) 4, scalar (.load .double 30 7 128#64) 4,
    scalar (.xor 30 30 29) 4, scalar (.and 30 30 6) 4, scalar (.xor 29 29 30) 4,
    scalar (.store .double 29 7 0) 4, scalar (.addi 7 7 8#64) 2,
    scalar (.branch .ltu 7 28 (-26#64)) 4]

def pointSelectImage := (Ed25519PublicKeyImage.RISCV64.point_mul.drop 85).take 8

theorem pointSelect_decodes : pointSelectImage.mapM decodeChunk = some pointSelectWord := by decide +kernel

def selectedWord (s : CPU) (bit : Bool) : Addr :=
  if bit then s.mem.read64 (s.reg 7#5 + 128#64) else s.mem.read64 (s.reg 7#5)

structure PointSelectView (s out : CPU) (bit : Bool) : Prop where
  memory : out.mem = s.mem.write64 (s.reg 7#5) (selectedWord s bit)
  cursor : out.reg 7#5 = s.reg 7#5 + 8#64
  limit : out.reg 28#5 = s.reg 28#5
  mask : out.reg 6#5 = s.reg 6#5
  stack : out.reg 2#5 = s.reg 2#5
  pc : out.pc = s.pc + (if s.reg 7#5 + 8#64 < s.reg 28#5 then 0#64 else 30#64)

private def afterSelectWord (s : CPU) : CPU :=
  let dst := s.reg 7#5
  let old := s.mem.read64 dst
  let incoming := s.mem.read64 (dst + 128#64)
  let part := (incoming ^^^ old) &&& s.reg 6#5
  let out := s.write (s.mem.write64 dst (old ^^^ part))
  ((((out.advance 26).put 29#5 old).put 30#5 part).put 29#5 (old ^^^ part)).put 7#5 (dst + 8#64)

private theorem select_setup (s : CPU) : execute (pointSelectWord.take 7) s = afterSelectWord s := by
  simp (config := {decide := true}) [pointSelectWord, afterSelectWord, execute, scalar, Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step,
    Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store, CPU.advance, CPU.put, CPU.reg,
    CPU.write, BitVec.add_assoc, Vector.set_set]

private theorem reg_setPC (s : CPU) (p : Addr) (r : Crypto.RISCV64.Reg) :
    ({s with pc := p} : CPU).reg r = s.reg r := rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem pointSelectWord_effect (s : CPU) (bit : Bool)
    (mask : s.reg 6#5 = if bit then -1#64 else 0#64) :
    PointSelectView s (execute pointSelectWord s) bit := by
  let prepared := afterSelectWord s
  have cursor : prepared.reg 7#5 = s.reg 7#5 + 8#64 := by simp [prepared, afterSelectWord]
  have limit : prepared.reg 28#5 = s.reg 28#5 := by simp (config := {decide := true}) [prepared, afterSelectWord]
  have condition : Branch.taken .ltu (prepared.reg 7#5) (prepared.reg 28#5) =
      decide (s.reg 7#5 + 8#64 < s.reg 28#5) := by
    rw [cursor, limit]
    rfl
  have mem : prepared.mem = s.mem.write64 (s.reg 7#5) (selectedWord s bit) := by
    change s.mem.write64 (s.reg 7#5)
      (s.mem.read64 (s.reg 7#5) ^^^
        ((s.mem.read64 (s.reg 7#5 + 128#64) ^^^ s.mem.read64 (s.reg 7#5)) &&& s.reg 6#5)) = _
    rw [BitVec.xor_comm (s.mem.read64 (s.reg 7#5 + 128#64)), xorMaskSelect _ _ _ bit mask]
    rfl
  have maskKept : prepared.reg 6#5 = s.reg 6#5 := by simp (config := {decide := true}) [prepared, afterSelectWord]
  have stack : prepared.reg 2#5 = s.reg 2#5 := by simp (config := {decide := true}) [prepared, afterSelectWord]
  have path : execute pointSelectWord s = (scalar (.branch .ltu 7 28 (-26#64)) 4).step
      (execute (pointSelectWord.take 7) s) := rfl
  have branchShape (x : CPU) : (scalar (.branch .ltu 7 28 (-26#64)) 4).step x =
      if Branch.taken .ltu (x.reg 7#5) (x.reg 28#5) then
        {x with pc := x.pc + (-26#64)} else x.advance 4 := rfl
  rw [path, select_setup s, branchShape, show afterSelectWord s = prepared by rfl, condition]
  by_cases more : s.reg 7#5 + 8#64 < s.reg 28#5
  · simp only [more, decide_true, if_true]
    let later : CPU := {prepared with pc := prepared.pc + (-26#64)}
    have kept (r : Crypto.RISCV64.Reg) : later.reg r = prepared.reg r := reg_setPC prepared _ r
    refine ⟨?_, (kept _).trans cursor, (kept _).trans limit,
      (kept _).trans maskKept, (kept _).trans stack, ?_⟩
    · exact mem
    · have pc : prepared.pc = s.pc + 26#64 := rfl
      change prepared.pc + (-26#64) = _
      rw [pc, if_pos more, BitVec.add_assoc, show 26#64 + (-26#64) = 0#64 from rfl]
  · simp only [more, decide_false, Bool.false_eq_true, if_false]
    refine ⟨mem, cursor, limit, maskKept, stack, ?_⟩
    have pc : prepared.pc = s.pc + 26#64 := rfl
    change prepared.pc + 4#64 = _
    rw [pc, if_neg more, BitVec.add_assoc]
    rfl

theorem pointSelectWord_keeps (s : CPU) (r : Crypto.RISCV64.Reg)
    (a : r ≠ 7#5) (b : r ≠ 29#5) (c : r ≠ 30#5) : (execute pointSelectWord s).reg r = s.reg r := by
  let prepared := afterSelectWord s
  have path : execute pointSelectWord s = (scalar (.branch .ltu 7 28 (-26#64)) 4).step
      (execute (pointSelectWord.take 7) s) := rfl
  have branchShape (x : CPU) : (scalar (.branch .ltu 7 28 (-26#64)) 4).step x =
      if Branch.taken .ltu (x.reg 7#5) (x.reg 28#5) then {x with pc := x.pc + (-26#64)} else x.advance 4 := rfl
  rw [path, select_setup s, branchShape, show afterSelectWord s = prepared by rfl]
  have kept : prepared.reg r = s.reg r := by
    simp only [prepared, afterSelectWord, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_write,
      Crypto.RISCV64.reg_advance, if_neg a, if_neg b, if_neg c]
    split
    · rename_i zero
      rw [zero, Crypto.RISCV64.reg_zero]
    · rfl
  split
  · exact (reg_setPC prepared _ r).trans kept
  · exact kept

end Crypto.Ed25519.PublicKey.RISCV64
