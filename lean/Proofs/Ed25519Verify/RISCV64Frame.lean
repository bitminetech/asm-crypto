import Proofs.Ed25519Verify.RISCV64Code
import Proofs.SHA512Block.RISCV64WideFrame

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (CPU Instruction)
open Crypto.Poly1305.RISCV64 (execute decodeChunk frameSlotAddress savedBase scalar)
open Crypto.SHA512Block.RISCV64 (wideEnter wideLeave wideEnter_effect wideLeave_effect)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlots)
open Crypto.HMACSHA256.ARM64 (writeWords)

def save := wideEnter 608
def restore := wideLeave 608

set_option maxRecDepth 16384 in
theorem frame_decodes :
    (image.take 14).mapM decodeChunk = some save ∧
    ((image.drop (image.length - 21)).take 15).mapM decodeChunk = some restore ∧
    image[image.length - 6]? = some returnFetchSuffix := by
  decide +kernel

def entered (s : CPU) := execute save s

def returned (s : CPU) := execute restore s

theorem entry_effect (s : CPU) :
    (entered s).regs = (s.put 2#5 (s.reg 2#5 - 720#64)).regs ∧
    (entered s).mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13 :=
  wideEnter_effect s 608

theorem return_effect (s : CPU) :
    (returned s).reg 2#5 = s.reg 2#5 + 720#64 ∧
    (returned s).pc = s.mem.read64 (s.reg 2#5 + 608#64) &&& ~~~(1#64) ∧
    (returned s).mem = s.mem ∧
    (∀ slot ∈ frameSlots, (returned s).reg slot.register = s.mem.read64 (frameSlotAddress 608 s slot)) :=
  wideLeave_effect s 608

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem entered_pc (s : CPU) : (entered s).pc = s.pc + 56#64 := by
  simp (config := {decide := true}) [entered, save, wideEnter, Crypto.Poly1305.RISCV64.callerEnter,
    frameSlots, execute, Crypto.SHA512Block.RISCV64.wideFrameOp,
    scalar, Crypto.SHA512Block.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.put, CPU.advance, CPU.write, BitVec.add_assoc]


set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem platform_registers (s : CPU) :
    (entered s).reg 3#5 = s.reg 3#5 ∧ (entered s).reg 4#5 = s.reg 4#5 ∧
    (returned s).reg 3#5 = s.reg 3#5 ∧ (returned s).reg 4#5 = s.reg 4#5 := by
  constructor
  · simp (config := {decide := true}) [CPU.reg, (entry_effect s).1, CPU.put]
  constructor
  · simp (config := {decide := true}) [CPU.reg, (entry_effect s).1, CPU.put]
  simp (config := {decide := true}) [returned, restore, wideLeave, Crypto.Poly1305.RISCV64.callerLeave,
    frameSlots, execute, Crypto.SHA512Block.RISCV64.wideFrameOp,
    scalar, Crypto.SHA512Block.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, CPU.reg, CPU.put, CPU.advance, CPU.write]

end Crypto.Ed25519.Verify.RISCV64
