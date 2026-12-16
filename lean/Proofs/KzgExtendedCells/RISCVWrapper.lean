import Proofs.KzgExtendedCells.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ExtendedCells.RISCV64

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


set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

def saved (s : CPU) : CPU :=
  let u := framed 0 s
  ((((((u.put 9#5 (u.reg 11#5)).put 18#5 (u.reg 12#5)).put 19#5 (u.reg 13#5)).put 14#5
     131072).put 14#5 (131072 + u.reg 11#5)).put 15#5 16384).advance 14

theorem enter_effect (s : CPU) : runCode enterCode s = saved s := by
  rw [enterCode,Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append]
  have lifted (ops : List Crypto.X25519.Invert.RISCV64.Op) (u : CPU) :
      runCode (ops.map Op.core) u = Crypto.Kzg.FrInverse.RISCV64.run ops u := by
    induction ops generalizing u with
    | nil => rfl
    | cons head tail ih => exact ih (head.step u)
  rw [lifted, Crypto.Kzg.FrInverse.RISCV64.frame_effect]
  simp (config := {decide := true}) [saved, runCode, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,  reg_zero, BitVec.zero_add]

  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, BitVec.add_assoc, reg_zero]
  all_goals rw [show (framed 0 s).reg 0#5 = 0#64 from reg_zero _, BitVec.zero_add]

def rootsReady (base : Addr) (s : CPU) : CPU :=
  (((s.put 10#5 (s.reg 18#5)).put 11#5 (s.reg 18#5)).put
    10#5 (inputAddress base riscvRootsOrderDelta)).advance 12

def encodeReady (s : CPU) := ((s.put 10#5 (s.reg 9#5)).put 11#5 (s.reg 19#5)).advance 4

def fftReady (base : Addr) (s : CPU) : CPU :=
  ((((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put
    12#5 (s.reg 18#5)).put 13#5 (inputAddress base riscvInverseDelta)).advance 20

def reversalReady (base : Addr) (s : CPU) : CPU :=
  (((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put
    12#5 (inputAddress base riscvReversalStrideDelta)).advance 18

theorem prepare_roots_effect (base : Addr) (s : CPU) (pc : s.pc = base + 60#64) :
    runCode prepareRoots s = rootsReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareRoots, rootsReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl

theorem prepare_encode_effect (s : CPU) :
    runCode prepareEncode s = encodeReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareEncode, encodeReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem prepare_reversal_effect (base : Addr) (s : CPU) (pc : s.pc = base + 100#64) :
    runCode prepareReversal s = reversalReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareReversal, reversalReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  rfl

theorem prepare_fft_effect (base : Addr) (s : CPU) (pc : s.pc = base + 76#64) :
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

theorem encode_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvEncodeCall) :
    (encodeCall.step s).pc = encodeBase base ∧
      (encodeCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvEncodeCall + 4) ∧
      (encodeCall.step s).mem = s.mem := by
  unfold encodeCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvEncodeCall + BitVec.ofInt 64 (riscvEncodeDelta - riscvEncodeCall) =
      BitVec.ofInt 64 riscvEncodeDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, encodeBase, inputAddress]

end Crypto.Kzg.ExtendedCells.RISCV64
