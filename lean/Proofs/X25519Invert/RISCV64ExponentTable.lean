import Proofs.X25519Invert.RISCV64ExponentBranch

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)

def execute (program : List Op) (s : CPU) : CPU := program.foldl (fun cur op => op.step cur) s

def tablePrefix : List Op :=
  [scalar (.srli 5 18 6) 4, scalar (.slli 5 5 3) 2, scalar (.auipc 6 0) 4,
   scalar (.addi 6 6 0x594#64) 4, scalar (.add 6 6 5) 2, scalar (.load .double 6 6 0) 4]

def tableAddress (s : CPU) (i : Nat) : Addr := s.pc + 0x59a#64 + BitVec.ofNat 64 (8 * (i / 64))

theorem table_prefix_decodes :
    [decodeAt 0x4e, decodeAt 0x52, decodeAt 0x54, decodeAt 0x58, decodeAt 0x5c, decodeAt 0x5e] =
      tablePrefix.map some := by decide +kernel

theorem scaled (i : Fin 255) :
    (BitVec.ofNat 64 i.val >>> 6) <<< 3 = BitVec.ofNat 64 (8 * (i.val / 64)) := by
  have all : ∀ j : Fin 255, (BitVec.ofNat 64 j.val >>> 6) <<< 3 = BitVec.ofNat 64 (8 * (j.val / 64)) := by
    decide +kernel
  exact all i

set_option maxRecDepth 8192 in
theorem table_prefix (s : CPU) (i : Fin 255) (index : s.reg 18#5 = BitVec.ofNat 64 i.val) :
    let out := execute tablePrefix s
    out.pc = s.pc + 20#64 ∧ out.reg 6#5 = s.mem.read64 (tableAddress s i.val) ∧
      (∀ r, r ≠ 5#5 → r ≠ 6#5 → out.reg r = s.reg r) ∧ out.mem = s.mem := by
  have shape : execute tablePrefix s =
      (((s.advance 20).put 5#5 (BitVec.ofNat 64 (8 * (i.val / 64)))).put 6#5 (s.mem.read64 (tableAddress s i.val))) := by
    simp (config := {decide := true}) [execute, tablePrefix, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load,
      Crypto.RISCV64.reg_put,
      Crypto.RISCV64.pc_advance, Crypto.RISCV64.pc_put, index, scaled, BitVec.add_assoc, tableAddress]
    simp [Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, BitVec.add_assoc]
  change (execute tablePrefix s).pc = _ ∧ (execute tablePrefix s).reg 6#5 = _ ∧ _ ∧ _
  rw [shape]
  simp (config := {decide := true}) [Crypto.RISCV64.reg_put, Crypto.RISCV64.CPU.advance,
    Crypto.RISCV64.pc_put]
  intro r r5 r6
  by_cases zero : r = 0#5 <;> simp [r5, r6, zero, Crypto.RISCV64.CPU.reg]

end Crypto.X25519.Invert.RISCV64
