import Proofs.P256PointAffine.RISCVEnterPower
import Proofs.P256PointLoad.WordMemory

namespace Crypto.P256.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero reg_put)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (Op scalar execute callerEnter callerLeave caller_enter_execution
  caller_return_pc caller_return_stack caller_return_memory caller_return_slot frameSlotAddress savedOffset reservedStack savedBase)
open Crypto.P256.PointLoad.RISCV64 (moveArgument)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def openFrame (s : CPU) : CPU := execute (callerEnter 64 ++ savePointers) s

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 40#64
  stack : t.reg 2 = s.reg 2 - 176#64
  input : t.reg 18 = s.reg 11
  output : t.reg 9 = s.reg 10
  pool : t.reg 27 = s.pc + 0x7a8#64
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 13

private theorem pointer_setup (s : CPU) :
    let out := execute savePointers s
    out.pc = s.pc + 12#64 ∧
      out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 11 ∧ out.reg 9 = s.reg 10 ∧
      out.reg 27 = s.pc + 0x78c#64 ∧ out.mem = s.mem := by
  simp (config := {decide := true}) [savePointers, execute, moveArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, BitVec.add_assoc]
  rfl

theorem open_frame_effect (s : CPU) : Opened s (openFrame s) := by
  let t := execute (callerEnter 64) s
  have frame := caller_enter_execution s 64
  have pc : t.pc = s.pc + 28#64 := frame.2.1
  have reads (r : Reg) (nz : r ≠ 0#5) (held : r ≠ 2#5) : t.reg r = s.reg r := by
    have same : t.reg r = (s.put 2#5 (reservedStack s 64)).reg r := by
      unfold Crypto.RISCV64.CPU.reg
      rw [show t.regs = _ from frame.1]
    rw [same]
    simp only [reg_put, if_neg held, if_neg (show r ≠ (0 : Reg) from nz)]
  obtain ⟨next, stack, input, output, pool, memory⟩ := pointer_setup t
  rw [openFrame, execute_append]
  refine ⟨?_, ?_, input.trans (reads 11 (by decide) (by decide)), output.trans (reads 10 (by decide) (by decide)),
    ?_, memory.trans frame.2.2⟩
  · rw [next, pc, BitVec.add_assoc]; rfl
  · rw [stack]
    change (execute (callerEnter 64) s).reg 2 = _
    have r : (execute (callerEnter 64) s).reg 2 = (s.put 2#5 (reservedStack s 64)).reg 2 := by
      unfold Crypto.RISCV64.CPU.reg
      rw [frame.1]
    rw [r, reg_put]
    rfl
  · rw [pool, pc, BitVec.add_assoc]; rfl

def ordinaryOne : Words := ⟨1, 0, 0, 0⟩

def seedFrame (s : CPU) : CPU := execute initializeOne s

structure Seeded (s t : CPU) : Prop where
  pc : t.pc = s.pc + 10#64
  stack : t.reg 2 = s.reg 2
  input : t.reg 18 = s.reg 18
  output : t.reg 9 = s.reg 9
  pool : t.reg 27 = s.reg 27
  memory : t.mem = writeLimbs s.mem (s.reg 2 + 32#64) ordinaryOne

theorem seed_frame_effect (s : CPU) : Seeded s (seedFrame s) := by
  constructor <;> simp (config := {decide := true}) [seedFrame, initializeOne, execute, scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_zero, writeLimbs, BitVec.add_assoc, ordinaryOne]
  rw [show s.reg 0#5 = 0#64 from reg_zero s]
  simp [Crypto.RISCV64.Width.store, writeWords, Crypto.P256.ModAdd.RISCV64.wordAt, BitVec.add_assoc]

def closeFrame (s : CPU) : CPU := execute (callerLeave 64) s

structure Closed (s t : CPU) : Prop where
  pc : t.pc = s.mem.read64 (s.reg 2 + 64#64) &&& ~~~(1#64)
  stack : t.reg 2 = s.reg 2 + 176#64
  registers : ∀ i : Fin 13,
    t.reg (frameSlot i.val).register = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (64 + 8 * i.val))
  memory : t.mem = s.mem

theorem close_frame_effect (s : CPU) : Closed s (closeFrame s) := by
  refine ⟨caller_return_pc _ _, caller_return_stack _ _, ?_, caller_return_memory _ _⟩
  intro i
  simpa only [frameSlotAddress, savedOffset, frameSlot_index] using caller_return_slot 64 s (frameSlot i.val) (frameSlot_mem i)

end Crypto.P256.PointAffine.RISCV64
