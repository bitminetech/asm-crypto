import Proofs.Secp256k1Sign.RISCVErase

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.RISCV64.Linked (Replay)

set_option maxRecDepth 28000
set_option maxHeartbeats 5000000

private theorem seed_targets {base : Addr} {s : CPU} {n : Nat} (pc : s.pc = base + 0x5ee#64)
    (count : s.reg 21 = BitVec.ofNat 64 n) (h : n = 16 ∨ n = 17) :
    (runOps testSeed s).pc = base + 0x5f6#64 ∧
    (n = 17 → (runOps (testSeed ++ testFirst) s).pc = base + 0x5fa#64) := by
  change s.regs[21] = BitVec.ofNat 64 n at count
  rcases h with rfl | rfl
  all_goals simp (config := {decide := true}) [testSeed,testFirst,runOps,scalar,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Branch.taken,CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,count,pc]

attribute [local irreducible] runOps observations

theorem Active.seed_branch {base s d e n} (h : Active base s d e)
    (pc : s.pc = base + 0x5ee#64) (count : s.reg 21 = BitVec.ofNat 64 n)
    (high : n = 16 ∨ n = 17) :
    Replay (program base) s (observations (seedPath n) s) (runOps (seedPath n) s) := by
  have c := h.context.scalar.point
  have one := testSeed_replay pc c.code c.exec
  obtain ⟨mid,next⟩ := seed_targets pc count high
  have two := testFirst_replay mid (one.keeps_code c.code) (one.keeps_exec (r := ()) c.exec)
  have pair : Replay (program base) s (observations (testSeed ++ testFirst) s)
      (runOps (testSeed ++ testFirst) s) := by
    rw [observations_append,run_append]
    exact one.append two
  rcases high with rfl | rfl
  · exact pair
  · have three := secondSeed_replay (next rfl) (pair.keeps_code c.code) (pair.keeps_exec (r := ()) c.exec)
    rw [seedPath,if_neg (by decide),if_neg (by decide),run_append,observations_append]
    exact pair.append three

end Crypto.Secp256k1.Sign.RISCV64
