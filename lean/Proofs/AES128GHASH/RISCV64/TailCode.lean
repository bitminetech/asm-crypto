import Proofs.AES128GHASH.RISCV64.Inner

open AES128GHASH.Image

namespace AES128GHASH.RV64

open Crypto.RISCV64 (CPU)
open Crypto.AES128CTR.RISCV64 (Op decodeChunk)

private def scalar (op : Crypto.RISCV64.Op) (width : Nat) : Op :=
  .core (Crypto.Poly1305.RISCV64.scalar op width)

def clearTail : List Op :=
  [scalar (.store .double 0 2 0) 2, scalar (.store .double 0 2 8) 2,
    scalar (.addi 5 0 0) 2]

def copyTailByte : List Op :=
  [scalar (.add 6 12 5) 4, scalar (.load .byte 7 6 0) 4, scalar (.add 6 2 5) 4,
   scalar (.store .byte 7 6 0) 4, scalar (.addi 5 5 1) 2,
   scalar (.branch .ltu 5 13 (-18#64)) 4]

def selectTail : List Op := [scalar (.add 12 0 2) 2, scalar (.addi 13 0 16) 2]

theorem tail_code_decodes :
    ((riscv64.filter fun (off, _) => 0x13c ≤ off && off < 0x142).map Prod.snd).mapM decodeChunk =
      some clearTail ∧
    ((riscv64.filter fun (off, _) => 0x142 ≤ off && off < 0x158).map Prod.snd).mapM decodeChunk =
      some copyTailByte ∧
    ((riscv64.filter fun (off, _) => 0x158 ≤ off && off < 0x15c).map Prod.snd).mapM decodeChunk =
      some selectTail := by decide +kernel

private theorem set_pc_reg (s : CPU) (pc : BitVec 64) (r : Crypto.RISCV64.Reg) :
    ({s with pc := pc} : CPU).reg r = s.reg r := rfl

theorem clear_effect (s : CPU) :
    let out := runDecoded clearTail s
    out.mem = (s.mem.write64 (s.reg 2#5) 0#64).write64 (s.reg 2#5 + 8#64) 0#64 ∧
    out.reg 5#5 = 0#64 ∧ out.pc = s.pc + 6#64 := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [clearTail, scalar, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.store,
    BitVec.add_assoc, z]

theorem select_effect (s : CPU) :
    let out := runDecoded selectTail s
    out.reg 12#5 = s.reg 2#5 ∧ out.reg 13#5 = 16#64 ∧ out.mem = s.mem ∧ out.pc = s.pc + 4#64 := by
  have z : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp (config := {decide := true}) [selectTail, scalar, runDecoded, Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, BitVec.add_assoc, z]

theorem copy_byte_effect (s : CPU) :
    let out := runDecoded copyTailByte s
    out.mem = s.mem.write8 (s.reg 2#5 + s.reg 5#5) (s.mem.read8 (s.reg 12#5 + s.reg 5#5)) ∧
    out.reg 5#5 = s.reg 5#5 + 1#64 ∧ out.reg 13#5 = s.reg 13#5 ∧
    out.reg 2#5 = s.reg 2#5 ∧ out.reg 12#5 = s.reg 12#5 ∧
    out.pc = (if (s.reg 5#5 + 1#64).toNat < (s.reg 13#5).toNat then s.pc else s.pc + 22#64) := by
  by_cases more : (s.reg 5#5 + 1#64).toNat < (s.reg 13#5).toNat <;>
    simp (config := {decide := true}) [copyTailByte, scalar, runDecoded, Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.Width.store, Crypto.RISCV64.Branch.taken, BitVec.ult_eq_decide,
      BitVec.add_assoc, more, set_pc_reg] <;>
    simp [Crypto.RISCV64.CPU.reg, BitVec.toNat_add] at more <;>
    simp [Crypto.RISCV64.CPU.reg, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.put,
      Crypto.RISCV64.CPU.write, BitVec.add_assoc, more]
  have notMore := Nat.not_lt.mpr more
  simp [notMore]

#print axioms tail_code_decodes
#print axioms copy_byte_effect
end AES128GHASH.RV64
