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
open Sign.RISCV64 (compareGate compare_effect)
open Crypto.P256.ModAdd.RISCV64 (flagWord)

private theorem take_r (s : CPU) :
    runOps [scalar (.branch .eq 5 0 1340) 4] s =
      s.advance (if s.reg 5 = 0#64 then 1340 else 4) := by
  by_cases h : s.regs[5] = 0#64 <;> simp (config := {decide := true})
    [runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,CPU.reg,CPU.advance,h]

attribute [local irreducible] runOps

theorem boundR_effect (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    GateResult s (runOps boundR s)
      (s.pc + if (scalarWords s).value < order then 72#64 else 1408#64) := by
  let t := runOps compareGate s
  have c : Sign.RISCV64.Compared s t := compare_effect s
  have flag : t.reg 5 = 0#64 ↔ ¬(scalarWords s).value < order := by
    rw [c.below,table,show order = orderWords.value from orderWords_value.symm,← borrow_limbs]
    cases (Crypto.P256.ModAdd.subLimbs (scalarWords s) orderWords).2 <;> decide
  rw [boundR,run_append,take_r]
  refine ⟨⟨c.r2,c.r18,c.r19,c.r20,c.r25,c.r21⟩,c.words,c.memory,?_⟩
  change t.pc + BitVec.ofNat 64 (if t.reg 5 = 0#64 then 1340 else 4) = _
  simp only [c.pc,flag]
  split <;> simp_all [BitVec.add_assoc]

end Crypto.Secp256k1.Verify.RISCV64
