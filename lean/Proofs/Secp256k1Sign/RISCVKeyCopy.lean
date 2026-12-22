import Proofs.Secp256k1Sign.RISCVBlocks
import Proofs.Secp256k1Sign.SeedBytes
import Proofs.Secp256k1Sign.Copy

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Copy (dest source offset word written iterate)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def keyCode : List Op :=
  [scalar (.add 7 9 6) 4,scalar (.load .byte 28 7 0) 4,
   scalar (.add 7 2 6) 4,scalar (.store .byte 28 7 121) 4,scalar (.addi 6 6 1) 2,
   scalar (.addi 29 0 32) 4,scalar (.branch .ltu 6 29 (-22#64)) 4]

theorem key_copy_bytes : span 326 7 = keyCode := by decide +kernel

structure KeyStep (s t : CPU) (i : Nat) : Prop where
  memory : t.mem = s.mem.write8 (s.reg 2 + 121#64 + BitVec.ofNat 64 i)
    (s.mem.read8 (s.reg 9 + BitVec.ofNat 64 i))
  cursor : t.reg 6 = BitVec.ofNat 64 (i+1)
  pc : t.pc = s.pc + if i+1 < 32 then 0#64 else 26#64
  stack : t.reg 2 = s.reg 2
  saved : ∀ r : Reg, 9#5 ≤ r → r ≤ 27#5 → t.reg r = s.reg r

theorem key_step (s : CPU) (i : Nat) (hi : i < 32) (cursor : s.reg 6 = BitVec.ofNat 64 i) :
    KeyStep s (runOps keyCode s) i := by
  change s.regs[6] = BitVec.ofNat 64 i at cursor
  have loc : BitVec.ofNat 64 i + 121#64 = 121#64 + BitVec.ofNat 64 i := BitVec.add_comm _ _
  have branch : (BitVec.ult (BitVec.ofNat 64 i + 1#64) 32#64 = true) ↔ i+1 < 32 := by
    simp [BitVec.ult]
    bv_omega
  by_cases test : i+1 < 32 <;> constructor
  all_goals try
    intro r lo upper
    have ne6 : 6 ≠ r.toNat := by bv_omega
    have ne7 : 7 ≠ r.toNat := by bv_omega
    have ne28 : 28 ≠ r.toNat := by bv_omega
    have ne29 : 29 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [keyCode,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.write,CPU.reg,
      Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,Crypto.RISCV64.Branch.taken,BitVec.add_assoc,
      BitVec.ofNat_add, *]

theorem key_step_public {s t : CPU} (pc : s.pc = t.pc)
    (key : s.reg 9 = t.reg 9)
    (stack : s.reg 2 = t.reg 2) (cursor : s.reg 6 = t.reg 6) :
    observations keyCode s = observations keyCode t := by
  have keyBits : s.regs[9] = t.regs[9] := key
  have stackBits : s.regs[2] = t.regs[2] := stack
  have cursorBits : s.regs[6] = t.regs[6] := cursor
  simp (config := {decide := true}) [keyCode, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.write,
    CPU.advance, CPU.reg, pc, keyBits, stackBits, cursorBits]

end Crypto.Secp256k1.Sign.RISCV64
