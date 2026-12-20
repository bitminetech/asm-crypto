import Proofs.P256Verify.RISCVGateAccess

namespace Crypto.P256.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.P256.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)
open Sign.RISCV64 (compareGate comparison_public compare_effect)

theorem resetFlag_public {s t : CPU} (pc : s.pc = t.pc) :
    observations resetFlag s = observations resetFlag t := by
  simp (config := {decide := true}) [resetFlag,observations,scalar,Op.accesses,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,

    pc]

theorem zeroGate_public (first : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (zeroGate first) s = observations (zeroGate first) t := by
  simp (config := {decide := true}) [zeroGate,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

theorem boundR_public {s t : CPU} (pc : s.pc = t.pc)
    (pool : s.reg 25 = t.reg 25) :
    observations boundR s = observations boundR t := by
  have here := (Sign.RISCV64.compare_effect s).pc.trans (by rw [(Sign.RISCV64.compare_effect t).pc,pc] :
    s.pc + 68#64 = (runOps compareGate t).pc)
  rw [boundR,observations_append,observations_append,comparison_public pc pool]
  change _ ++ [[Access.fetch (runOps compareGate s).pc 4]] = _ ++ [[Access.fetch (runOps compareGate t).pc 4]]
  rw [here]

theorem boundS_public {s t : CPU} (pc : s.pc = t.pc)
    (pool : s.reg 25 = t.reg 25) :
    observations boundS s = observations boundS t := by
  have here := (Sign.RISCV64.compare_effect s).pc.trans (by rw [(Sign.RISCV64.compare_effect t).pc,pc] :
    s.pc + 68#64 = (runOps compareGate t).pc)
  rw [boundS,observations_append,observations_append,comparison_public pc pool]
  change _ ++ [[Access.fetch (runOps compareGate s).pc 4]] = _ ++ [[Access.fetch (runOps compareGate t).pc 4]]
  rw [here]

end Crypto.P256.Verify.RISCV64
