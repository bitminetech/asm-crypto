import Proofs.BlsSkToPk.RISCVCode
import Proofs.Secp256k1PointMul.RISCVBoundary

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly)
open Crypto.Poly1305.RISCV64 (caller_enter_execution callerEnter callerLeave)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def saveCode := liftPoly (callerEnter 320)

def pointers := [scalar (.add 9 0 10) 2, scalar (.add 18 0 11) 2,
  scalar (.add 10 0 9) 2, scalar (.add 11 0 2) 2]

theorem capture_bytes : capture = saveCode ++ pointers := by decide +kernel
theorem restore_bytes : restore = liftPoly (callerLeave 320) := by decide +kernel

def saved (s : CPU) := execute saveCode s

structure SavedFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 432#64
  input : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 11#5
  shared : t.reg 12#5 = s.reg 12#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = s.pc + 28#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem save_effect (s : CPU) : SavedFrame s (saved s) := by
  have native := caller_enter_execution s 320
  have next : saved s = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 320) s :=
    execute_liftPoly _ _
  have regs : (saved s).regs = (s.put 2#5 (s.reg 2#5 - 432#64)).regs := by rw [next]; exact native.1
  have read (r : BitVec 5) : (saved s).reg r = (s.put 2#5 (s.reg 2#5 - 432#64)).reg r := by
    simp only [CPU.reg, regs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [next, native.2.1]
  · rw [next, native.2.2]; rfl

structure Captured (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 432#64
  input : t.reg 10 = s.reg 10
  output : t.reg 18 = s.reg 11
  scalar : t.reg 11 = t.reg 2
  pc : t.pc = s.pc + 36#64
  memory : t.mem = (saved s).mem

private theorem capture_aux (s u : CPU) (h : SavedFrame s u) :
    Captured s (execute pointers u) := by
  constructor <;> simp (config := {decide := true}) [pointers, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance, Crypto.RISCV64.reg_zero,
    h.input,h.output,h.stack,h.pc,h.memory,(save_effect s).memory, BitVec.add_assoc,
    CPU.put, CPU.advance] <;> simp_all [CPU.reg]
  · simpa [CPU.reg] using h.stack
  · simpa [CPU.reg] using h.output

theorem capture_effect (s : CPU) : Captured s (execute capture s) := by
  rw [capture_bytes]
  simpa only [execute,List.foldl_append,saved] using capture_aux s (saved s) (save_effect s)

end Crypto.BlsSkToPk.RISCV64
