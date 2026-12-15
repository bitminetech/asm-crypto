import Proofs.Secp256k1LiftX.RISCVNative
import Proofs.Secp256k1ECDH.RISCVInput
import Proofs.Secp256k1ECDH.RISCVLinked
import Proofs.Secp256k1PointMul.RISCVBoundary

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (orderWords valid)

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar)
open Crypto.Secp256k1.PointMul.RISCV64 (saveCode restoreCode execute_liftPoly)
open Crypto.Poly1305.RISCV64 (caller_enter_execution caller_leave_execution)
open Crypto.Kzg.FrFromDigest (digestAt digestValue)

set_option maxRecDepth 16000
set_option maxHeartbeats 4200000

open Crypto.AES128CTR.RISCV64 (aesCall)
def pointPointers : List Op :=
  [scalar (.add 19 0 10) 2, scalar (.add 9 0 11) 2, scalar (.add 18 0 12) 2,
    scalar (.addi 11 2 32) 2, scalar (.add 10 0 19) 2]
def callLoad : Op := .core (aesCall 5834#64)
def entryCode : List Op := (saveCode ++ pointPointers) ++ [callLoad]
def peerGate : List Op := [scalar (.branch .ne 10 0 706) 4]

theorem entry_bytes : span 0 20 = entryCode := by decide +kernel
theorem branch_bytes : span 20 1 = peerGate := by decide +kernel
theorem restore_bytes : span 219 15 = restoreCode := by decide +kernel

private theorem execute_append (left right : List Op) (s : CPU) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

def saved (s : CPU) := execute saveCode s
def pointed (s : CPU) := execute pointPointers (saved s)
def loadStart (s : CPU) := execute entryCode s

structure SavedFrame (s t : CPU) : Prop where
  stack : t.reg 2#5 = s.reg 2#5 - 400#64
  input : t.reg 10#5 = s.reg 10#5
  output : t.reg 11#5 = s.reg 11#5
  shared : t.reg 12#5 = s.reg 12#5
  link : t.reg 1#5 = s.reg 1#5
  pc : t.pc = s.pc + 28#64
  memory : t.mem = Crypto.HMACSHA256.ARM64.writeWords s.mem (s.reg 2#5 - 112#64)
    (fun i => s.reg (Crypto.HMACSHA256.RISCV64.frameSlot i).register) 13

theorem save_effect (s : CPU) : SavedFrame s (saved s) := by
  have native := caller_enter_execution s 288
  have next : saved s = Crypto.Poly1305.RISCV64.execute (Crypto.Poly1305.RISCV64.callerEnter 288) s :=
    execute_liftPoly _ _
  have regs : (saved s).regs = (s.put 2#5 (s.reg 2#5 - 400#64)).regs := by rw [next]; exact native.1
  have read (r : BitVec 5) : (saved s).reg r = (s.put 2#5 (s.reg 2#5 - 400#64)).reg r := by
    simp only [CPU.reg, regs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [read, Crypto.RISCV64.reg_put]; rfl
  · rw [next, native.2.1]
  · rw [next, native.2.2]; rfl

structure Pointers (s t : CPU) : Prop where
  input : t.reg 9#5 = s.reg 11#5
  output : t.reg 18#5 = s.reg 12#5
  peer : t.reg 10#5 = s.reg 10#5
  target : t.reg 11#5 = s.reg 2#5 + 32#64
  sp : t.reg 2#5 = s.reg 2#5
  link : t.reg 1#5 = s.reg 1#5
  mem : t.mem = s.mem
  pc : t.pc = s.pc + 10#64

theorem pointer_effect (s : CPU) : Pointers s (execute pointPointers s) := by
  constructor <;> simp (config := {decide := true}) [pointPointers, execute, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, CPU.reg, CPU.put, CPU.advance, BitVec.add_assoc]

end Crypto.Secp256k1.ECDH.RISCV64
