import Proofs.Secp256k1Sign.RISCVExit

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Secp256k1.PublicKey (orderWords)

set_option maxRecDepth 18000
set_option maxHeartbeats 1800000

theorem exhaustion_public {s t : CPU} (pc : s.pc = t.pc) :
    observations exhaustion s = observations exhaustion t ∧ observations overflow s = observations overflow t := by
  simp [exhaustion,overflow,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,pc]

theorem fetch_public (off : Addr) (width : Nat) {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2) :
    observations (fetchWords off width) s = observations (fetchWords off width) t := by
  change s.regs[2] = t.regs[2] at sp
  simp (config := {decide := true}) [fetchWords,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc,sp]

attribute [local irreducible] runOps observations

theorem recovery_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (pool : s.reg 25 = t.reg 25) (tableS : wordsAt s (s.reg 25) = orderWords)
    (tableT : wordsAt t (t.reg 25) = orderWords)
    (same : (wordsAt s (s.reg 2 + 128#64)).value < order ↔ (wordsAt t (t.reg 2 + 128#64)).value < order) :
    observations recovery s = observations recovery t ∧ (runOps recovery s).pc = (runOps recovery t).pc := by
  have a := fetch_effect s 128 2
  have b := fetch_effect t 128 2
  have ap : (runOps (fetchWords 128 2) s).pc = (runOps (fetchWords 128 2) t).pc := by rw [a.pc,b.pc,pc]
  have table := a.table.trans (pool.trans b.table.symm)
  have mid : (runOps compareGate (runOps (fetchWords 128 2) s)).pc =
      (runOps compareGate (runOps (fetchWords 128 2) t)).pc := by rw [(compare_effect _).pc,(compare_effect _).pc,ap]
  constructor
  · simp only [recovery,observations_append,run_append,fetch_public _ _ pc sp,
      comparison_public ap table,(exhaustion_public mid).2]
  · rw [(recovery_effect s tableS).pc,(recovery_effect t tableT).pc]
    simp only [pc,same]

end Crypto.Secp256k1.Sign.RISCV64
