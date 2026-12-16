import Proofs.KzgInterpolate.RISCVInverseRun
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

open Crypto.RISCV64 (Addr CPU Access)
open Crypto.RISCV64.Linked (ExtendedOp Images Loaded Replay checkFragment)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode decodeChunk)
open Crypto.X25519.Invert.RISCV64 (execute observations DataGrants)

set_option maxHeartbeats 650000
set_option maxRecDepth 6000

def invertReady (_base : Addr) (s : CPU) : CPU :=
  ((((s.put 10#5 (s.reg 19#5)).put 5#5 1#64).put 5#5 2048#64).put
    11#5 (s.reg 18#5 + 2048#64)).advance 10

def shiftReady (base : Addr) (s : CPU) : CPU :=
  (((((s.put 10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvReversalOrderDelta)).put
    5#5 1#64).put 5#5 2048#64).put 12#5 (s.reg 18#5 + 2048#64)).advance 18

theorem prepare_invert_effect (base : Addr) (s : CPU) (pc : s.pc = base + 94#64) :
    runCode prepareInvert s = invertReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareInvert, invertReady, inputPointer, offset, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem invert_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvInvertCall) :
    (invertCall.step s).pc = invertBase base ∧
      (invertCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvInvertCall + 4) ∧
      (invertCall.step s).mem = s.mem := by
  unfold invertCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvInvertCall + BitVec.ofInt 64 (riscvInvertDelta - riscvInvertCall) =
      BitVec.ofInt 64 riscvInvertDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, invertBase, inputAddress]

def invertFragment := (prepareInvert ++ [invertCall]).filterMap projectWrapper

theorem invert_checked (base : Addr) :
    checkFragment (images base) () 94 invertFragment = true := by
  change checkFragment (images 0) () 94 invertFragment = true
  decide +kernel

theorem invert_fragment_exec (base : Addr) (s : CPU) (pc : s.pc = base + 94#64) :
    execute invertFragment s = invertCall.step (invertReady base s) := by
  rw [lifted_execute]
  have code : invertFragment.map Op.core = prepareInvert ++ [invertCall] := by decide +kernel
  rw [code, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append, prepare_invert_effect base s pc]
  rfl

def invertEntry (base : Addr) (s : CPU) := invertCall.step (invertReady base s)

theorem invert_entry_edge {base : Addr} {s : CPU} (pc : s.pc = base + 94#64) :
    (invertEntry base s).pc = invertBase base ∧ (invertEntry base s).reg 1#5 = base + 108#64 ∧
      (invertEntry base s).mem = s.mem := by
  have site : (invertReady base s).pc = base + BitVec.ofNat 64 riscvInvertCall := by
    change s.pc + 10#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact invert_edge site


theorem prepare_shift_effect (base : Addr) (s : CPU) (pc : s.pc = base + 108#64) :
    runCode prepareShift s = shiftReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareShift, shiftReady, inputPointer, offset, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem shift_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvShiftCall) :
    (shiftCall.step s).pc = shiftBase base ∧
      (shiftCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvShiftCall + 4) ∧
      (shiftCall.step s).mem = s.mem := by
  unfold shiftCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvShiftCall + BitVec.ofInt 64 (riscvShiftDelta - riscvShiftCall) =
      BitVec.ofInt 64 riscvShiftDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, shiftBase, inputAddress]

def shiftFragment := (prepareShift ++ [shiftCall]).filterMap projectWrapper

theorem shift_checked (base : Addr) :
    checkFragment (images base) () 108 shiftFragment = true := by
  change checkFragment (images 0) () 108 shiftFragment = true
  decide +kernel

theorem shift_fragment_exec (base : Addr) (s : CPU) (pc : s.pc = base + 108#64) :
    execute shiftFragment s = shiftCall.step (shiftReady base s) := by
  rw [lifted_execute]
  have code : shiftFragment.map Op.core = prepareShift ++ [shiftCall] := by decide +kernel
  rw [code, Crypto.Kzg.RootsOfUnity.Qualified.RISCV64.run_append, prepare_shift_effect base s pc]
  rfl

def shiftEntry (base : Addr) (s : CPU) := shiftCall.step (shiftReady base s)

theorem shift_entry_edge {base : Addr} {s : CPU} (pc : s.pc = base + 108#64) :
    (shiftEntry base s).pc = shiftBase base ∧ (shiftEntry base s).reg 1#5 = base + 130#64 ∧
      (shiftEntry base s).mem = s.mem := by
  have site : (shiftReady base s).pc = base + BitVec.ofNat 64 riscvShiftCall := by
    change s.pc + 18#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  exact shift_edge site


end Crypto.Kzg.Interpolate.RISCV64
