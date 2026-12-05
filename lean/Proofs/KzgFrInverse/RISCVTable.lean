import Proofs.KzgFrInverse.RISCVExponentBranch
import Proofs.KzgFrInverse.RISCVEntry

namespace Crypto.Kzg.FrInverse.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar)

def tablePrefix : List Op :=
  [scalar (.srli 5#5 19#5 6#64) 4,
   scalar (.slli 5#5 5#5 3#64) 2,
   scalar (.add 5#5 5#5 18#5) 2,
   scalar (.load .double 5#5 5#5 0#64) 4]

theorem table_sites :
    [powerAt 0x60, powerAt 0x64, powerAt 0x66, powerAt 0x68] = tablePrefix.map some ∧
    [powerAt 0x8a, powerAt 0x8e, powerAt 0x90, powerAt 0x92] = tablePrefix.map some := by decide +kernel

def tableAddress (s : CPU) (i : Nat) : Addr := s.reg 18#5 + BitVec.ofNat 64 (8 * (i / 64))

theorem scaled_index (i : Fin 256) :
    ((BitVec.ofNat 64 i.val >>> 6) <<< 3) = BitVec.ofNat 64 (8 * (i.val / 64)) := by
  have all : ∀ j : Fin 256, ((BitVec.ofNat 64 j.val >>> 6) <<< 3) =
      BitVec.ofNat 64 (8 * (j.val / 64)) := by decide +kernel
  exact all i

set_option maxRecDepth 8192 in
theorem table_read (s : CPU) (i : Fin 256) (count : s.reg 19#5 = BitVec.ofNat 64 i.val) :
    let atTest := run tablePrefix s
    atTest.reg 5#5 = s.mem.read64 (tableAddress s i.val) ∧
      atTest.reg 19#5 = s.reg 19#5 ∧ atTest.reg 18#5 = s.reg 18#5 ∧
      atTest.pc = s.pc + 12#64 ∧ atTest.mem = s.mem := by
  have counter : s.regs[19] = BitVec.ofNat 64 i.val := count
  simp (config := {decide := true}) [run, tablePrefix, scalar, tableAddress,
    Crypto.X25519.Invert.RISCV64.Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, CPU.reg, CPU.advance, CPU.put, BitVec.add_assoc, counter, scaled_index,
    BitVec.add_comm]
  calc
    _ = s.pc + (4#64 + 2#64 + 2#64 + 4#64) := by ac_rfl
    _ = _ := rfl

end Crypto.Kzg.FrInverse.RISCV64
