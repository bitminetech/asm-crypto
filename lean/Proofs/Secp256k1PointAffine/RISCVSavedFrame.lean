import Proofs.Secp256k1PointAffine.RISCVSpills
import Proofs.Secp256k1PointAffine.RISCVEnterPower
import Proofs.P256PointLoad.WordMemory

namespace Crypto.Secp256k1.PointAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access reg_zero reg_put)
open Crypto.HMACSHA256.RISCV64 (frameSlot frameSlot_mem frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Poly1305.RISCV64 (Op scalar execute)
open Crypto.P256.PointLoad.RISCV64 (moveArgument)
open Crypto.P256.ModAdd (Words)
open Crypto.P256.ModAdd.RISCV64 (writeLimbs)
open Crypto.X25519.Add.RISCV64 (execute_append)

set_option maxRecDepth 17000
set_option maxHeartbeats 5000000

def openFrame (s : CPU) : CPU := execute (callerEnter 96 ++ savePointers) s

structure Opened (s t : CPU) : Prop where
  pc : t.pc = s.pc + 28#64
  stack : t.reg 2 = s.reg 2 - 160#64
  input : t.reg 18 = s.reg 10
  output : t.reg 9 = s.reg 11
  pool : t.reg 21 = s.pc + 0x7a8#64
  memory : t.mem = writeWords s.mem (savedBase s) (fun i => s.reg (frameSlot i).register) 7

  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

private theorem pointer_setup (s : CPU) :
    let out := execute savePointers s
    out.pc = s.pc + 12#64 ∧
      out.reg 2 = s.reg 2 ∧ out.reg 18 = s.reg 10 ∧ out.reg 9 = s.reg 11 ∧
      out.reg 21 = s.pc + 0x798#64 ∧ out.mem = s.mem ∧
      out.reg 22 = s.reg 22 ∧ out.reg 23 = s.reg 23 ∧ out.reg 24 = s.reg 24 ∧ out.reg 25 = s.reg 25 ∧ out.reg 26 = s.reg 26 ∧ out.reg 27 = s.reg 27 := by
  simp (config := {decide := true}) [savePointers, execute, moveArgument, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, reg_put, reg_zero, BitVec.add_assoc]
  rfl

theorem open_frame_effect (s : CPU) : Opened s (openFrame s) := by
  let t := execute (callerEnter 96) s
  have frame := caller_enter_execution s 96
  have pc : t.pc = s.pc + 16#64 := frame.2.1
  have reads (r : Reg) (nz : r ≠ 0#5) (held : r ≠ 2#5) : t.reg r = s.reg r := by
    have same : t.reg r = (s.put 2#5 (reservedStack s 96)).reg r := by
      unfold Crypto.RISCV64.CPU.reg
      rw [show t.regs = _ from frame.1]
    rw [same]
    simp only [reg_put, if_neg held, if_neg (show r ≠ (0 : Reg) from nz)]
  obtain ⟨next, stack, input, output, pool, memory, r22, r23, r24, r25, r26, r27⟩ := pointer_setup t
  rw [openFrame, execute_append]
  refine ⟨?_, ?_, input.trans (reads 10 (by decide) (by decide)), output.trans (reads 11 (by decide) (by decide)),
    ?_, memory.trans frame.2.2,
    r22.trans (reads 22 (by decide) (by decide)),
    r23.trans (reads 23 (by decide) (by decide)),
    r24.trans (reads 24 (by decide) (by decide)),
    r25.trans (reads 25 (by decide) (by decide)),
    r26.trans (reads 26 (by decide) (by decide)),
    r27.trans (reads 27 (by decide) (by decide))⟩
  · rw [next, pc, BitVec.add_assoc]; rfl
  · rw [stack]
    change (execute (callerEnter 96) s).reg 2 = _
    have r : (execute (callerEnter 96) s).reg 2 = (s.put 2#5 (reservedStack s 96)).reg 2 := by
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
  pool : t.reg 21 = s.reg 21
  memory : t.mem = writeLimbs s.mem (s.reg 2 + 32#64) ordinaryOne

  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27

theorem seed_frame_effect (s : CPU) : Seeded s (seedFrame s) := by
  constructor <;> simp (config := {decide := true}) [seedFrame, initializeOne, execute, scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_put, reg_zero, writeLimbs, BitVec.add_assoc, ordinaryOne]
  rw [show s.reg 0#5 = 0#64 from reg_zero s]
  simp [Crypto.RISCV64.Width.store, writeWords, Crypto.P256.ModAdd.RISCV64.wordAt, BitVec.add_assoc]

def closeFrame (s : CPU) : CPU := execute (callerLeave 96) s

structure Closed (s t : CPU) : Prop where
  pc : t.pc = s.mem.read64 (s.reg 2 + 96#64) &&& ~~~(1#64)
  stack : t.reg 2 = s.reg 2 + 160#64
  registers : ∀ i : Fin 7,
    t.reg (frameSlot i.val).register = s.mem.read64 (s.reg 2 + BitVec.ofNat 64 (96 + 8 * i.val))
  memory : t.mem = s.mem

  r22 : t.reg 22 = s.reg 22
  r23 : t.reg 23 = s.reg 23
  r24 : t.reg 24 = s.reg 24
  r25 : t.reg 25 = s.reg 25
  r26 : t.reg 26 = s.reg 26
  r27 : t.reg 27 = s.reg 27
  status : t.reg 10 = s.reg 10

theorem close_frame_effect (s : CPU) : Closed s (closeFrame s) := by
  refine ⟨caller_return_pc _ _, caller_return_stack _ _, ?_, caller_return_memory _ _,
    caller_untouched 96 s 22 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 23 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 24 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 25 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 26 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 27 (by decide) (by decide) (by decide +kernel),
    caller_untouched 96 s 10 (by decide) (by decide) (by decide +kernel)⟩
  intro i
  simpa only [frameSlotAddress, savedOffset, (by decide +kernel : ∀ j : Fin 7, (frameSlot j.val).index = j.val) i] using caller_return_slot 96 s (frameSlot i.val) ((by decide +kernel : ∀ j : Fin 7, frameSlot j.val ∈ frameSlots) i)

end Crypto.Secp256k1.PointAffine.RISCV64
