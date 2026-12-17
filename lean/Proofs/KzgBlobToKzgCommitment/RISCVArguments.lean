import Proofs.KzgBlobToKzgCommitment.RISCVEntry
import Proofs.KzgRootsOfUnity.Qualified.RISCVArgs
import Proofs.KzgFrInverse.RISCVFrameBridge

set_option autoImplicit false

namespace Crypto.Kzg.BlobToKzgCommitment.RISCV64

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


def headerMem (s : CPU) :=
  (s.mem.write64 (s.reg 21#5 + 131216#64) 4096#64).write64 (s.reg 21#5 + 131224#64) 168232#64

def lincombReady (s : CPU) : CPU :=
  let poly := s.reg 21#5
  let point := poly + 131072#64
  let a := (((s.put 5#5 131072#64).put 22#5 point).put 10#5 point).put 11#5 (s.reg 9#5)
  let b := ((a.put 12#5 poly).put 13#5 4096#64).put 14#5 (poly + 131216#64)
  let c := (((b.put 5#5 36864#64).put 5#5 37160#64).put 13#5 131072#64).put 5#5 168232#64
  let d := (((c.put 5#5 point).put 10#5 (s.reg 9#5)).put 11#5 poly).put 12#5 (poly + 131216#64)
  ((((d.put 13#5 (poly + 131224#64)).put 14#5 point).advance 50).write (headerMem s))

def compressReady (s : CPU) :=
  ((s.put 10#5 (s.reg 22#5)).put 11#5 (s.reg 20#5)).advance 4

theorem prepare_lincomb_effect (s : CPU) :
    runCode prepareLincomb s = lincombReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareLincomb,lincombReady,allocate,headers,arguments,headerMem,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem prepare_compress_effect (s : CPU) :
    runCode prepareCompress s = compressReady s := by
  have zero : s.reg 0#5 = 0#64 := reg_zero s
  simp (config := {decide := true}) [runCode,prepareCompress,compressReady,allocate,headers,arguments,headerMem,move,Op.step,scalar,
    Crypto.X25519.Invert.RISCV64.scalar,Crypto.X25519.Invert.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.scalar,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.reg_put,zero,reg_zero,BitVec.zero_add]
  all_goals simp (config := {decide := true}) [CPU.advance,CPU.put,CPU.write,Crypto.RISCV64.Width.store,zero,BitVec.add_assoc]
  all_goals rfl

theorem lincomb_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvLincombCall) :
    (lincombCall.step s).pc = lincombBase base ∧ (lincombCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvLincombCall + 4) ∧
      (lincombCall.step s).mem = s.mem := by
  unfold lincombCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvLincombCall + BitVec.ofInt 64 (riscvLincombDelta - riscvLincombCall) =
      BitVec.ofInt 64 riscvLincombDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, lincombBase, inputAddress]

theorem compress_edge {base : Addr} {s : CPU} (site : s.pc = base + BitVec.ofNat 64 riscvCompressCall) :
    (compressCall.step s).pc = compressBase base ∧ (compressCall.step s).reg 1#5 = base + BitVec.ofNat 64 (riscvCompressCall + 4) ∧
      (compressCall.step s).mem = s.mem := by
  unfold compressCall
  rw [near_call_pc, near_call_reg, near_call_mem, site, BitVec.add_assoc, BitVec.add_assoc]
  have target : BitVec.ofNat 64 riscvCompressCall + BitVec.ofInt 64 (riscvCompressDelta - riscvCompressCall) =
      BitVec.ofInt 64 riscvCompressDelta := by decide +kernel
  rw [target]
  simp (config := {decide := true}) [reg_put, compressBase, inputAddress]


end Crypto.Kzg.BlobToKzgCommitment.RISCV64
