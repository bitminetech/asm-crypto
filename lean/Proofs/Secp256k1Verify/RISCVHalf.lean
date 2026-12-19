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
open Crypto.Kzg.FrFromBytes (borrow_limbs)
open Crypto.P256.ModAdd (Words subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord single_borrow sub_lo borrow_after_sub)
open Sign.RISCV64 (aboveNext lowLt lowSub)

theorem half_effect (s : CPU) :
    let t := runOps compareHalf s
    GateResult s t (s.pc + 76#64) ∧
    t.reg 5 = flagWord (subLimbs (wordsAt s (s.pc + 5706#64)) (scalarWords s)).2 := by
  refine ⟨⟨?_,?_,?_,?_⟩,?_⟩
  case' refine_1 => constructor
  all_goals simp (config := {decide := true}) [compareHalf,aboveNext,runOps,scalar,
    Crypto.Poly1305.RISCV64.scalar,lowLt,lowSub,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Width.load,CPU.advance,CPU.put,CPU.reg,
    scalarWords,wordsAt,subLimbs,BitVec.add_assoc,-BitVec.toNat_sub,-BitVec.toNat_ofNat,-BitVec.toNat_or]
  all_goals simp only [single_borrow,sub_lo,borrow_after_sub]


end Crypto.Secp256k1.Verify.RISCV64
