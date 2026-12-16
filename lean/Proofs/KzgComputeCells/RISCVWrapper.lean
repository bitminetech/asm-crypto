import Proofs.KzgComputeCells.RISCVCode
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ComputeCells.RISCV64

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

def parseReady (base : Addr) (s : CPU) : CPU :=
  ((((s.put 20#5 (s.reg 18#5 + 8#64)).put 12#5 (s.reg 18#5 + 8#64)).put
    10#5 (s.reg 9#5)).put 11#5 (inputAddress base riscvCountDelta)).advance 16

def coeffReady (s : CPU) : CPU :=
  ((((s.put 5#5 131072).put 21#5 (s.reg 20#5 + 131072#64)).put 10#5
    (s.reg 20#5)).put 11#5 (s.reg 20#5 + 131072#64)).advance 12

def extendReady (s : CPU) : CPU :=
  (((((s.put 10#5 (s.reg 20#5)).put 11#5 (s.reg 21#5)).put 12#5 262144).put
    12#5 (262144#64 + s.reg 21#5)).put 13#5 (s.reg 19#5)).advance 12

theorem prepare_parse_effect (base : Addr) (s : CPU) (pc : s.pc = base + 46#64) :
    runCode prepareParse s = parseReady base s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareParse, parseReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, pc, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem parse_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvParseCall) :
    (parseCall.step s).pc = parseBase base ∧ (parseCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvParseCall + 4) ∧
      (parseCall.step s).mem = s.mem := by
  unfold parseCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvParseCall + BitVec.ofInt 64 (riscvParseDelta - riscvParseCall) =
      BitVec.ofInt 64 riscvParseDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, parseBase, inputAddress]

theorem prepare_coeff_effect (s : CPU) :
    runCode prepareCoeff s = coeffReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareCoeff, coeffReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem coeff_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvCoeffCall) :
    (coeffCall.step s).pc = coeffBase base ∧ (coeffCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvCoeffCall + 4) ∧
      (coeffCall.step s).mem = s.mem := by
  unfold coeffCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvCoeffCall + BitVec.ofInt 64 (riscvCoeffDelta - riscvCoeffCall) =
      BitVec.ofInt 64 riscvCoeffDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, coeffBase, inputAddress]

theorem prepare_extend_effect (s : CPU) :
    runCode prepareExtend s = extendReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode, prepareExtend, extendReady, inputPointer, move, Op.step, scalar,
    Crypto.X25519.Invert.RISCV64.scalar, Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put, zero, reg_zero, BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance, CPU.put, zero, inputAddress, BitVec.add_assoc]
  all_goals rfl

theorem extend_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvExtendCall) :
    (extendCall.step s).pc = extendBase base ∧ (extendCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvExtendCall + 4) ∧
      (extendCall.step s).mem = s.mem := by
  unfold extendCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvExtendCall + BitVec.ofInt 64 (riscvExtendDelta - riscvExtendCall) =
      BitVec.ofInt 64 riscvExtendDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, extendBase, inputAddress]

end Crypto.Kzg.ComputeCells.RISCV64
