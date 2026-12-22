import Proofs.Secp256k1Verify.RISCVSaved

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Crypto.Secp256k1.PublicKey (limbOr limbOr_zero orderWords orderWords_value)
open Sign (order)
open Sign.RISCV64 (scalarWords wordsAt)


theorem zero_effect (first : Bool) (s : CPU) :
    GateResult s (runOps (zeroGate first) s)
      (s.pc + if (scalarWords s).value = 0 then (if first then 1424#64 else 1024#64) else 16#64) := by
  have z := limbOr_zero (scalarWords s)
  simp only [← z]
  have test : limbOr (scalarWords s) = (s.regs[14] ||| s.regs[15] ||| s.regs[16] ||| s.regs[17]) := rfl
  rw [test]
  refine ⟨?_,?_,?_,?_⟩
  case' refine_1 => constructor
  all_goals simp (config := {decide := true}) [zeroGate,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,scalarWords,BitVec.add_assoc]
  all_goals cases first <;> split <;> simp_all

end Crypto.Secp256k1.Verify.RISCV64
