import Proofs.Secp256k1Verify.RISCVHalf

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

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
open Crypto.P256.ModAdd.RISCV64 (flagWord)
private theorem take_s (s : CPU) :
    runOps [scalar (.branch .ne 5 0 932) 4] s =
      s.advance (if s.reg 5 = 0#64 then 4 else 932) := by
  by_cases h : s.regs[5] = 0#64 <;> simp (config := {decide := true})
    [runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]


attribute [local irreducible] runOps

theorem boundS_effect (s : CPU)
    (half : (wordsAt s (s.pc + 5706#64)).value = order / 2) :
    GateResult s (runOps boundS s)
      (s.pc + if order / 2 < (scalarWords s).value then 1008#64 else 80#64) := by
  let t := runOps compareHalf s
  obtain ⟨c,k⟩ := half_effect s
  have flag : t.reg 5 = 0#64 ↔ ¬ order / 2 < (scalarWords s).value := by
    rw [k,← half,← borrow_limbs]
    cases (Crypto.P256.ModAdd.subLimbs (wordsAt s (s.pc + 5706#64)) (scalarWords s)).2 <;> decide
  rw [boundS,run_append,take_s]
  refine ⟨⟨c.stack,c.digest,c.signature,c.output,c.pool,c.flag⟩,c.words,c.memory,?_⟩
  change t.pc + BitVec.ofNat 64 (if t.reg 5 = 0#64 then 4 else 932) = _
  simp only [t] at flag ⊢
  simp only [c.pc,flag]
  by_cases high : order / 2 < (scalarWords s).value <;> simp [high,BitVec.add_assoc]

end Crypto.Secp256k1.Verify.RISCV64
