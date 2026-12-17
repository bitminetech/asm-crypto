import Proofs.KzgG1Lincomb.RISCVOperations
import Proofs.Secp256k1PointMul.RISCVBoundary

namespace Crypto.Kzg.G1Lincomb.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (liftPoly execute_liftPoly)
open Crypto.Poly1305.RISCV64 (caller_enter_execution callerEnter callerLeave)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

def saveCode := liftPoly (callerEnter 0)

def saved (s : CPU) := execute saveCode s

structure SavedFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 112#64
  input : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 11#5
  shared : t.reg 12#5 = s.reg 12#5
  dest : t.reg 13#5 = s.reg 13#5
  result : t.reg 14#5 = s.reg 14#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = s.pc + 28#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem save_effect (s : CPU) : SavedFrame s (saved s) := by
  have native := caller_enter_execution s 0
  have next : saved s = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 0) s :=
    execute_liftPoly _ _
  have regs : (saved s).regs = (s.put 2#5 (s.reg 2#5 - 112#64)).regs := by rw [next]; exact native.1
  have read (r : BitVec 5) : (saved s).reg r = (s.put 2#5 (s.reg 2#5 - 112#64)).reg r := by
    simp only [CPU.reg, regs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [next, native.2.1]
  · rw [next, native.2.2]; rfl


end Crypto.Kzg.G1Lincomb.RISCV64
