import Proofs.AES128GCMAE.RISCVInitialCode
import Proofs.AES128CTR.RISCV64CtrXorLeaf

namespace Crypto.AES128GCMAE.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.AES128CTR.RISCV64 (Op runDecoded ctrXorPC)

def ciphertextArgs : List Op :=
  [scalar (.addi 23 21 24) 4, scalar (.add 10 0 2) 2, scalar (.addi 11 2 800) 2,
    scalar (.load .double 12 19 8) 4, scalar (.add 12 12 19) 2, scalar (.add 13 0 23) 2,
    scalar (.add 14 0 22) 2, scalar (.addi 15 0 1) 2, jal 0x574]

set_option maxRecDepth 11000 in
theorem rv_ciphertext_args : checkFragment 0xc8 ciphertextArgs = true := by decide +kernel

structure CiphertextArguments (s out : CPU) : Prop where
  pc : out.pc = s.pc + 0x588#64
  link : out.reg 1#5 = s.pc + 24#64
  stack : out.reg 2#5 = s.reg 2#5
  keys : out.reg 10#5 = s.reg 2#5
  counter : out.reg 11#5 = s.reg 2#5 + 800#64
  source : out.reg 12#5 = s.reg 19#5 + s.mem.read64 (s.reg 19#5 + 8#64)
  target : out.reg 13#5 = s.reg 21#5 + 24#64
  count : out.reg 14#5 = s.reg 22#5
  mode : out.reg 15#5 = 1#64
  payload : out.reg 23#5 = s.reg 21#5 + 24#64
  memory : out.mem = s.mem
  saved : ∀ r ∈ ([18#5, 19#5, 20#5, 21#5, 22#5] : List Reg), out.reg r = s.reg r

attribute [local irreducible] Arm64.Memory.read64

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3500000 in
theorem ciphertext_args_effect (s : CPU) : CiphertextArguments s (runDecoded ciphertextArgs s) := by
  unfold ciphertextArgs
  simp only [runDecoded, List.foldl_cons, List.foldl_nil]
  simp (config := {decide := true}) only [scalar, jal, Op.step, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance,
    Crypto.RISCV64.memory_put, Crypto.RISCV64.memory_advance, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance,
    if_false, if_true, BitVec.add_assoc, BitVec.reduceAdd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals try simp (config := {decide := true}) [CPU.reg, CPU.put, CPU.advance, BitVec.zero_add]
  all_goals try rfl
  all_goals first
    | exact BitVec.add_comm _ _
    | skip

end Crypto.AES128GCMAE.RISCV64
