import Proofs.KzgFrFromDigest.RISCVMemory
import Proofs.KzgFrFromDigest.RISCVRestore

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.Baseline
open Crypto.Poly1305.RISCV64 (Op execute align_link)
open Crypto.X25519.Add.RISCV64 (scalar execute_append)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta address_delta)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs)
open EthLib.Base.ByteOrder (toLE ofLE)

def multiplied (s : CPU) := execute Crypto.Kzg.FrMul.RISCV64.program (called s)

theorem Invocation.native_mul {base : Addr} (c : Invocation base) :
    ∃ output : Words, Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) output :=
  Crypto.Kzg.FrMul.RISCV64.serial_effect _ c.multiply_inputs

theorem Invocation.mul_pc {base : Addr} (c : Invocation base) (w : Words)
    (h : Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (multiplied c.cpu).pc = continueAt base := by
  have pc : (multiplied c.cpu).pc = (called c.cpu).reg 1#5 &&& ~~~(1 : Addr) := h.pc
  rw [pc, (prepared c).link]
  apply align_link
  unfold continueAt
  rw [BitVec.toNat_add]
  have even := c.codeAlign
  change (base.toNat + 348) % (2^64) % 2 = 0
  omega

def finished (s : CPU) : CPU := execute afterCall (multiplied s)

theorem Invocation.finished_memory {base : Addr} (c : Invocation base) :
    (finished c.cpu).mem = (multiplied c.cpu).mem := by
  change (execute epilogue (multiplied c.cpu)).mem = _
  rw [frame_exit, after_frame_memory]

theorem Invocation.finished_sp {base : Addr} (c : Invocation base) (w : Words)
    (h : Crypto.Kzg.FrMul.RISCV64.SerialResult (called c.cpu) (multiplied c.cpu) w) :
    (finished c.cpu).reg 2#5 = c.cpu.reg 2#5 := by
  change (execute epilogue (multiplied c.cpu)).reg 2#5 = _
  have sp : (multiplied c.cpu).reg 2#5 = (called c.cpu).reg 2#5 := h.stack
  rw [frame_exit, restored_stack, sp, (prepared c).sp, frameBase, BitVec.sub_add_cancel]

end Crypto.Kzg.FrFromDigest.RISCV64
