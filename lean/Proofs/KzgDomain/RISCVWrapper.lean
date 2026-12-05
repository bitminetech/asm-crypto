import Proofs.KzgDomain.RISCVCode
import Proofs.KzgRootsOfUnity.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.Domain.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.RISCV64 (Op runCode scalar move near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp)

def rootsReady (s : CPU) : CPU :=
  (((framed 0 s).put 9#5 (s.reg 10#5)).put 11#5 4096#64).advance 4

def reversalReady (s : CPU) : CPU :=
  (((s.put 10#5 (s.reg 9#5)).put 11#5 4096#64).put 12#5 32#64).advance 8

private theorem root_args_effect (s : CPU) : runCode [move 9 10, sizeArg] s =
    ((s.put 9#5 (s.reg 10#5)).put 11#5 4096#64).advance 4 := by
  simp (config := {decide := true}) [runCode, sizeArg, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_zero]
  have z : s.reg 0#5 = 0#64 := reg_zero s
  simp [CPU.advance, CPU.put, BitVec.add_assoc, z, BitVec.zero_add]

theorem prepare_roots_effect (s : CPU) : runCode prepareRoots s = rootsReady s := by
  unfold prepareRoots
  rw [Crypto.Kzg.RootsOfUnity.RISCV64.run_append]
  have lifted (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons head tail ih => exact ih (head.step u)
  rw [lifted, Crypto.Kzg.FrInverse.RISCV64.frame_effect, root_args_effect]
  have arg : (framed 0 s).reg 10#5 = s.reg 10#5 := by
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ (by decide)
  rw [arg]
  rfl

theorem prepare_reversal_effect (s : CPU) : runCode prepareReversal s = reversalReady s := by
  simp (config := {decide := true}) [runCode, prepareReversal, reversalReady, sizeArg, strideArg, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    reg_zero]
  have z : s.reg 0#5 = 0#64 := reg_zero s
  simp [CPU.advance, CPU.put, BitVec.add_assoc, z, BitVec.zero_add]

theorem roots_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvRootsCall) :
    (rootsCall.step s).pc = rootsBase base ∧ (rootsCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvRootsCall + 4) ∧
      (rootsCall.step s).mem = s.mem := by
  unfold rootsCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvRootsCall + BitVec.ofInt 64 (riscvRootsDelta - riscvRootsCall) =
      BitVec.ofInt 64 riscvRootsDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, rootsBase]

theorem reversal_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvReversalCall) :
    (reversalCall.step s).pc = reversalBase base ∧
      (reversalCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvReversalCall + 4) ∧
      (reversalCall.step s).mem = s.mem := by
  unfold reversalCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvReversalCall + BitVec.ofInt 64 (riscvReversalDelta - riscvReversalCall) =
      BitVec.ofInt 64 riscvReversalDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, reversalBase]

end Crypto.Kzg.Domain.RISCV64
