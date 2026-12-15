import Proofs.BlsKeyCacheFill.RISCVFrame
import Proofs.Secp256k1PointMul.RISCVBoundary

namespace Crypto.BlsKeyCacheFill.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly)
open Crypto.Poly1305.RISCV64 (caller_enter_execution callerEnter callerLeave)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def saveCode := liftPoly (callerEnter 144)

def pointers := [scalar (.add 9 0 10) 2, scalar (.load .double 18 11 0) 4,
  scalar (.load .double 12 12 0) 2, scalar (.add 19 0 13) 2,
  scalar (.load .double 5 19 24) 4, scalar (.add 20 18 12) 4]
def sumGate := [scalar (.branch .ltu 20 18 8) 4]

theorem capture_bytes : capture = saveCode ++ pointers ++ sumGate := by decide +kernel

def saved (s : CPU) := execute saveCode s

structure SavedFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 256#64
  input : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 11#5
  shared : t.reg 12#5 = s.reg 12#5
  dest : t.reg 13#5 = s.reg 13#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = s.pc + 28#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem save_effect (s : CPU) : SavedFrame s (saved s) := by
  have native := caller_enter_execution s 144
  have next : saved s = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 144) s :=
    execute_liftPoly _ _
  have regs : (saved s).regs = (s.put 2#5 (s.reg 2#5 - 256#64)).regs := by rw [next]; exact native.1
  have read (r : BitVec 5) : (saved s).reg r = (s.put 2#5 (s.reg 2#5 - 256#64)).reg r := by
    simp only [CPU.reg, regs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [next, native.2.1]
  · rw [next, native.2.2]; rfl

structure Initialized (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 256#64
  input : t.reg 9 = s.reg 10
  first : t.reg 18 = (saved s).mem.read64 (s.reg 11)
  dest : t.reg 19 = s.reg 13
  bound : t.reg 20 = (saved s).mem.read64 (s.reg 11) + (saved s).mem.read64 (s.reg 12)
  capacity : t.reg 5 = (saved s).mem.read64 (s.reg 13 + 24#64)
  pc : t.pc = s.pc + 46#64
  memory : t.mem = (saved s).mem

private theorem capture_aux (s u : CPU) (h : SavedFrame s u) :
    Initialized s (execute pointers u) := by
  have m : u.mem = (saved s).mem := h.memory.trans (save_effect s).memory.symm
  constructor <;> simp (config := {decide := true}) [pointers, execute, scalar, Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, h.input,h.pc,m,BitVec.add_assoc, CPU.put, CPU.advance] <;>
    simp [CPU.reg,show u.regs[10] = s.regs[10] by simpa [CPU.reg] using h.input,
      show u.regs[11] = s.regs[11] by simpa [CPU.reg] using h.output,
      show u.regs[12] = s.regs[12] by simpa [CPU.reg] using h.shared,
      show u.regs[13] = s.regs[13] by simpa [CPU.reg] using h.dest,
      show u.regs[2] = s.regs[2] - 256#64 by simpa [CPU.reg] using h.stack]

theorem initial_effect (s : CPU) : Initialized s (execute (saveCode ++ pointers) s) := by
  simpa only [execute,List.foldl_append,saved] using capture_aux s (saved s) (save_effect s)

end Crypto.BlsKeyCacheFill.RISCV64
