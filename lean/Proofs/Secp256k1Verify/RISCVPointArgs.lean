import Proofs.Secp256k1Verify.PointStage
import Proofs.Secp256k1Verify.RISCVBlocks
import Proofs.Secp256k1Verify.RISCVArgs

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs : Stage → List Op
  | .generator => [scalar (.addi 12 2 192) 2,scalar (.addi 11 2 672) 2,scalar (.addi 10 2 96) 2]
  | .peer => [scalar (.addi 12 2 288) 2,scalar (.addi 11 2 704) 2,scalar (.add 10 0 2) 2]
  | .combine => [scalar (.addi 10 2 192) 2,scalar (.addi 11 2 288) 2,scalar (.addi 12 2 384) 2]
  | .normalize => [scalar (.addi 10 2 384) 2,scalar (.addi 11 2 480) 2]

def pointOffset : Stage → Nat
  | .generator => 1580
  | .peer => 1590
  | .combine => 1600
  | .normalize => 1610

def pointFirst : Stage → Nat
  | .generator => 463
  | .peer => 467
  | .combine => 471
  | .normalize => 475

def pointWidth : Stage → BitVec 64
  | .generator => 6
  | .peer => 6
  | .combine => 6
  | .normalize => 4

theorem point_bytes : ∀ stage : Stage,
    span (pointFirst stage) (pointArgs stage).length = pointArgs stage ∧
    (pointOffset stage,pointFirst stage,(pointArgs stage).length) ∈ blocks := by
  intro stage
  cases stage <;> decide +kernel

structure PointPrepared (stage : Stage) (s t : CPU) : Prop where
  first : t.reg 10 = s.reg 2 + stage.left
  second : t.reg 11 = s.reg 2 + stage.right
  product : stage ≠ .normalize → t.reg 12 = s.reg 2 + stage.dst
  pc : t.pc = s.pc + pointWidth stage
  memory : t.mem = s.mem
  saved : ∀ r : Reg, (r < 10#5 ∨ 13#5 < r) → t.reg r = s.reg r

theorem point_effect_args (stage : Stage) (s : CPU) :
    PointPrepared stage s (runOps (pointArgs stage) s) := by
  cases stage <;> constructor
  all_goals try
    intro r hr
    have h0 : 10 ≠ r.toNat := by bv_omega
    have h1 : 11 ≠ r.toNat := by bv_omega
    have h2 : 12 ≠ r.toNat := by bv_omega
    have h3 : 13 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [Stage.left,Stage.right,Stage.dst,pointWidth,pointArgs,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]

theorem point_args_public (stage : Stage) {s t : CPU} (pc : s.pc = t.pc) :
    observations (pointArgs stage) s = observations (pointArgs stage) t := by
  cases stage
  all_goals simp (config := {decide := true}) [pointArgs,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

private theorem point_data (stage : Stage) (s : CPU) : DataGrants (pointArgs stage) s := by
  cases stage
  · exact ⟨rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,trivial⟩

theorem point_args_replay (stage : Stage) {base s} (pc : s.pc = base + BitVec.ofNat 64 (pointOffset stage))
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants VerifyImage.RISCV64.instructions base s) :
    Replay (program base) s (observations (pointArgs stage) s)
      (runOps (pointArgs stage) s) := by
  have h := block_checked base (point_bytes stage).2 (point_bytes stage).1
  exact fragment_replay h pc code exec (point_data _ s)

end Crypto.Secp256k1.Verify.RISCV64
