import Proofs.Secp256k1Verify.RISCVScalarCode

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

structure Saved (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2
  digest : t.reg 18 = s.reg 18
  signature : t.reg 19 = s.reg 19
  output : t.reg 20 = s.reg 20
  pool : t.reg 25 = s.reg 25
  flag : t.reg 21 = s.reg 21

theorem Saved.trans {s t u} (p : Saved s t) (q : Saved t u) : Saved s u :=
  ⟨q.stack.trans p.stack,q.digest.trans p.digest,q.signature.trans p.signature,q.output.trans p.output,q.pool.trans p.pool,q.flag.trans p.flag⟩

structure GateResult (s t : CPU) (whereTo : BitVec 64) : Prop extends Saved s t where
  words : scalarWords t = scalarWords s
  memory : t.mem = s.mem
  pc : t.pc = whereTo

theorem reset_effect (s : CPU) :
    let t := runOps resetFlag s
    t.pc = s.pc + 2#64 ∧ t.mem = s.mem ∧
    t.reg 2 = s.reg 2 ∧
    t.reg 18 = s.reg 18 ∧
    t.reg 19 = s.reg 19 ∧
    t.reg 20 = s.reg 20 ∧
    t.reg 25 = s.reg 25 ∧
    t.reg 21 = 0#64 := by
  simp (config := {decide := true}) [resetFlag,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.reg,CPU.advance,CPU.put]

theorem input_saved (src : Source) (s : CPU) :
    Saved s (runOps (loadInput src) s) := by
  have h := read_input src s
  exact ⟨h.saved 2 (by decide) (by decide) (by decide) (by decide) (by decide),
    h.saved 18 (by decide) (by decide) (by decide) (by decide) (by decide),
    h.saved 19 (by decide) (by decide) (by decide) (by decide) (by decide),
    h.saved 20 (by decide) (by decide) (by decide) (by decide) (by decide),
    h.saved 25 (by decide) (by decide) (by decide) (by decide) (by decide),
    h.saved 21 (by decide) (by decide) (by decide) (by decide) (by decide)⟩

end Crypto.Secp256k1.Verify.RISCV64
