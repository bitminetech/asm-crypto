import Proofs.KzgInterpolate.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.Interpolate.RISCV64

open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode scalar move near_call_pc near_call_reg near_call_mem)
open Crypto.Kzg.FrInverse.RISCV64 (framed entered_frame_matches)
open Crypto.HMACSHA256.RISCV64 (enteredFrame_pc enteredFrame_sp)

@[local simp] private theorem register_projection
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (r : Reg) :
    (CPU.mk pc s.regs mem).reg r = s.reg r := rfl

@[local simp] private theorem register_after_put
    (s : CPU) (pc : Addr) (mem : Arm64.Memory) (w r : Reg) (value : Addr) :
    (CPU.mk pc (s.put w value).regs mem).reg r = (s.put w value).reg r := rfl

def rootsReady (base : Addr) (s : CPU) : CPU :=
  ((((((framed 0 s).put 9#5 (s.reg 10#5)).put 19#5 (s.reg 11#5)).put
        18#5 (s.reg 12#5)).put 11#5 (s.reg 12#5)).put
    10#5 (inputAddress base riscvRootsOrderDelta)).advance 16

def fftReady (base : Addr) (s : CPU) : CPU :=
  ((((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put
    12#5 (s.reg 18#5)).put 13#5 (inputAddress base riscvInverseDelta)).advance 20

def reversalReady (base : Addr) (s : CPU) : CPU :=
  (((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put
    12#5 (inputAddress base riscvReversalStrideDelta)).advance 18

private theorem root_args_effect (base : Addr) (s : CPU) (pc : s.pc = base + 28#64) :
    runCode ([move 9 10, move 19 11, move 18 12, move 11 18] ++ inputPointer 10 riscvRootsOrderDelta 36) s =
      (((((s.put 9#5 (s.reg 10#5)).put 19#5 (s.reg 11#5)).put
        18#5 (s.reg 12#5)).put 11#5 (s.reg 12#5)).put
        10#5 (inputAddress base riscvRootsOrderDelta)).advance 16 := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl

theorem prepare_roots_effect (base : Addr) (s : CPU) (pc : s.pc = base) :
    runCode prepareRoots s = rootsReady base s := by
  unfold prepareRoots
  rw [List.append_assoc]
  rw [Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append]
  have lifted (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons head tail ih => exact ih (head.step u)
  rw [lifted, Crypto.Kzg.FrInverse.RISCV64.frame_effect]
  have position : (framed 0 s).pc = base + 28#64 := by
    rw [(entered_frame_matches s).1, enteredFrame_pc, pc]
  rw [root_args_effect base _ position]
  have arg : (framed 0 s).reg 10#5 = s.reg 10#5 := by
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ (by decide)
  have arg1 : (framed 0 s).reg 11#5 = s.reg 11#5 := by
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ (by decide)
  have arg2 : (framed 0 s).reg 12#5 = s.reg 12#5 := by
    rw [(entered_frame_matches s).1]
    exact Crypto.HMACSHA256.RISCV64.enteredFrame_reg .key s _ (by decide)
  rw [arg,arg1,arg2]
  rfl

theorem prepare_reversal_effect (base : Addr) (s : CPU) (pc : s.pc = base + 48#64) :
    runCode prepareReversal s = reversalReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareReversal, reversalReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl

theorem prepare_fft_effect (base : Addr) (s : CPU) (pc : s.pc = base + 70#64) :
    runCode prepareFft s = fftReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareFft, fftReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl

theorem roots_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvRootsCall) :
    (rootsCall.step s).pc = rootsBase base ∧ (rootsCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvRootsCall + 4) ∧
      (rootsCall.step s).mem = s.mem := by
  unfold rootsCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvRootsCall + BitVec.ofInt 64 (riscvRootsDelta - riscvRootsCall) =
      BitVec.ofInt 64 riscvRootsDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, rootsBase, inputAddress]

theorem reversal_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvReversalCall) :
    (reversalCall.step s).pc = reversalBase base ∧
      (reversalCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvReversalCall + 4) ∧
      (reversalCall.step s).mem = s.mem := by
  unfold reversalCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvReversalCall + BitVec.ofInt 64 (riscvReversalDelta - riscvReversalCall) =
      BitVec.ofInt 64 riscvReversalDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, reversalBase, inputAddress]

theorem fft_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvFftCall) :
    (fftCall.step s).pc = fftBase base ∧
      (fftCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvFftCall + 4) ∧
      (fftCall.step s).mem = s.mem := by
  unfold fftCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvFftCall + BitVec.ofInt 64 (riscvFftDelta - riscvFftCall) =
      BitVec.ofInt 64 riscvFftDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, fftBase, inputAddress]

end Crypto.Kzg.Interpolate.RISCV64
