import Proofs.BlsG1Mul.RISCVStandardCopyReplay

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (checkFragment Replay fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op scalar execute observations DataGrants)

set_option maxRecDepth 18000
set_option maxHeartbeats 11000000

def initArgs := span 19 3

theorem init_args_exact : initArgs =
    [scalar (.add 29 0 21) 2, scalar (.add 30 0 2) 2, scalar (.addi 7 0 18) 2] := by decide +kernel

theorem copy_args_exact : copyArgs =
    [scalar (.add 29 0 21) 2, scalar (.addi 30 2 144) 4, scalar (.addi 7 0 18) 2] := by decide +kernel

private def referenceImages : Crypto.RISCV64.Linked.Images Image where
  bytes
    | .main => Crypto.BlsG1MulProfileImage.riscvInstructions
    | .add r => r.bytes
    | .double r => r.bytes
  address := fun _ => 0
  decoder
    | .main => Crypto.P256.PointMul.RISCV64.decodeChunk
    | .add _ | .double _ => decodeChild

theorem init_args_checked (entry : CPU) :
    checkFragment (imagesAt entry) .main 50 initArgs = true := by
  change checkFragment referenceImages .main 50 (span 19 3) = true
  decide +kernel

theorem copy_args_effect (s : CPU) :
    let t := execute copyArgs s
    t.reg 29#5 = s.reg 21#5 ∧ t.reg 30#5 = s.reg 2#5 + 144#64 ∧
    t.reg 7#5 = 18#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 8#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [copy_args_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem init_args_effect (s : CPU) :
    let t := execute initArgs s
    t.reg 29#5 = s.reg 21#5 ∧ t.reg 30#5 = s.reg 2#5 ∧
    t.reg 7#5 = 18#64 ∧ t.mem = s.mem ∧ t.pc = s.pc + 6#64 ∧
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
    t.reg 19#5 = s.reg 19#5 ∧ t.reg 20#5 = s.reg 20#5 ∧ t.reg 21#5 = s.reg 21#5 := by
  simp (config := {decide := true}) [init_args_exact, execute, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.CPU.put, Crypto.RISCV64.CPU.advance, Crypto.RISCV64.CPU.reg,
    BitVec.add_assoc]

theorem copy_setup_grants (s : CPU) : DataGrants initArgs s ∧ DataGrants copyArgs s := by
  simp (config := {decide := true}) [init_args_exact, copy_args_exact, DataGrants, Op.accesses,
    scalar, Crypto.Poly1305.RISCV64.scalar, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem copy_setup_replay (entry s : CPU) (init : Bool)
    (loaded : Crypto.RISCV64.Linked.Loaded (imagesAt entry) s.mem)
    (executable : Crypto.Poly1305.RISCV64.CodeGrants
      ((imagesAt entry).bytes .main) ((imagesAt entry).address .main) s)
    (pc : s.pc = entry.pc + (if init then 50#64 else 86#64)) :
    let code := if init then initArgs else copyArgs
    Replay (imagesAt entry) s (observations code s) (execute code s) := by
  cases init
  · exact fragment_replay (checked_blocks entry).2.2.2.1 pc loaded executable (copy_setup_grants s).2
  · exact fragment_replay (init_args_checked entry) pc loaded executable (copy_setup_grants s).1

#print axioms copy_args_effect
#print axioms init_args_effect
#print axioms copy_setup_replay
end Crypto.BlsG1Mul.Standard.RISCV64
