import Proofs.KzgComputeKzgProof.RISCVEntry
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.ComputeKzgProof.RISCV64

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


def decodeReady (s : CPU) : CPU :=
  (((((s).put 5#5 (131072#64)).put 24#5 (s.reg 23#5 + 131072#64)).put 10#5 (s.reg 19#5)).put 11#5 (s.reg 23#5 + 131072#64)).advance 12

theorem prepare_decode_effect (s : CPU) :
    runCode prepareDecode s = decodeReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareDecode,decodeReady,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem decode_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvDecodeCall) :
    (decodeCall.step s).pc = decodeBase base ∧ (decodeCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvDecodeCall + 4) ∧
      (decodeCall.step s).mem = s.mem := by
  unfold decodeCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvDecodeCall + BitVec.ofInt 64 (riscvDecodeDelta - riscvDecodeCall) =
      BitVec.ofInt 64 riscvDecodeDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, decodeBase, inputAddress]



def openingReady (s : CPU) : CPU :=
  (((((((s).put 10#5 (s.reg 9#5)).put 11#5 (s.reg 23#5)).put 12#5 (s.reg 24#5)).put 13#5 (s.reg 24#5 + 208#64)).put 14#5 (s.reg 24#5 + 64#64)).put 15#5 (s.reg 24#5 + 32#64)).advance 18

theorem prepare_opening_effect (s : CPU) :
    runCode prepareOpening s = openingReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareOpening,openingReady,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem opening_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvOpeningCall) :
    (openingCall.step s).pc = openingBase base ∧ (openingCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvOpeningCall + 4) ∧
      (openingCall.step s).mem = s.mem := by
  unfold openingCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvOpeningCall + BitVec.ofInt 64 (riscvOpeningDelta - riscvOpeningCall) =
      BitVec.ofInt 64 riscvOpeningDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, openingBase, inputAddress]



def compressReady (s : CPU) : CPU :=
  (((s).put 10#5 (s.reg 24#5 + 64#64)).put 11#5 (s.reg 21#5)).advance 6

theorem prepare_compress_effect (s : CPU) :
    runCode prepareCompress s = compressReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareCompress,compressReady,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem compress_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvCompressCall) :
    (compressCall.step s).pc = compressBase base ∧ (compressCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvCompressCall + 4) ∧
      (compressCall.step s).mem = s.mem := by
  unfold compressCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvCompressCall + BitVec.ofInt 64 (riscvCompressDelta - riscvCompressCall) =
      BitVec.ofInt 64 riscvCompressDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, compressBase, inputAddress]



def encodeReady (s : CPU) : CPU :=
  (((s).put 10#5 (s.reg 24#5 + 32#64)).put 11#5 (s.reg 22#5)).advance 6

theorem prepare_encode_effect (s : CPU) :
    runCode prepareEncode s = encodeReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareEncode,encodeReady,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem encode_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvEncodeCall) :
    (encodeCall.step s).pc = encodeBase base ∧ (encodeCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvEncodeCall + 4) ∧
      (encodeCall.step s).mem = s.mem := by
  unfold encodeCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvEncodeCall + BitVec.ofInt 64 (riscvEncodeDelta - riscvEncodeCall) =
      BitVec.ofInt 64 riscvEncodeDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, encodeBase, inputAddress]




end Crypto.Kzg.ComputeKzgProof.RISCV64
