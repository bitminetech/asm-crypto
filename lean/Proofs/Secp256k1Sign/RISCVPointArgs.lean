import Proofs.Secp256k1Sign.RISCVBlocks
import Proofs.Secp256k1Sign.RISCVArgs

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (DataGrants)

set_option maxRecDepth 32000
set_option maxHeartbeats 5500000

def pointArgs (mul : Bool) : List Op :=
  if mul then
    [scalar (.addi 12 2 616) 2,scalar (.addi 11 2 488) 2,scalar (.addi 10 2 520) 2]
  else [scalar (.addi 10 2 616) 2,scalar (.addi 11 2 712) 2]

def pointSite (mul : Bool) : Fin 14 := if mul then 3 else 4

def pointOffset (mul : Bool) : Nat := if mul then 2016 else 2026
def pointFirst (mul : Bool) : Nat := if mul then 590 else 594

theorem point_bytes : ∀ mul : Bool,
    span (pointFirst mul) (pointArgs mul).length = pointArgs mul ∧
    (pointOffset mul,pointFirst mul,(pointArgs mul).length) ∈ blocks := by
  decide +kernel

structure PointPrepared (mul : Bool) (s t : CPU) : Prop where
  first : t.reg 10 = s.reg 2 + if mul then 520#64 else 616#64
  second : t.reg 11 = s.reg 2 + if mul then 488#64 else 712#64
  product : mul = true → t.reg 12 = s.reg 2 + 616#64
  pc : t.pc = s.pc + if mul then 6#64 else 4#64
  memory : t.mem = s.mem
  saved : ∀ r : Reg, (r < 10#5 ∨ 13#5 < r) → t.reg r = s.reg r

theorem point_effect_args (mul : Bool) (s : CPU) :
    PointPrepared mul s (runOps (pointArgs mul) s) := by
  cases mul <;> constructor
  all_goals try
    intro r hr
    have h0 : 10 ≠ r.toNat := by bv_omega
    have h1 : 11 ≠ r.toNat := by bv_omega
    have h2 : 12 ≠ r.toNat := by bv_omega
    have h3 : 13 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [pointArgs,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc, *]

theorem point_args_public (mul : Bool) {s t : CPU} (pc : s.pc = t.pc) :
    observations (pointArgs mul) s = observations (pointArgs mul) t := by
  cases mul
  all_goals simp (config := {decide := true}) [pointArgs,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,pc]

private theorem point_data (mul : Bool) (s : CPU) : DataGrants (pointArgs mul) s := by
  cases mul
  · exact ⟨rfl,rfl,trivial⟩
  · exact ⟨rfl,rfl,rfl,trivial⟩

theorem point_args_replay (mul : Bool) {base s} (pc : s.pc = base + BitVec.ofNat 64 (pointOffset mul))
    (code : Loaded (program base) s.mem)
    (exec : CodeGrants SignImage.RISCV64.instructions base s) :
    Replay (program base) s (observations (pointArgs mul) s)
      (runOps (pointArgs mul) s) := by
  have h := block_checked base (point_bytes mul).2 (point_bytes mul).1
  exact fragment_replay h pc code exec (point_data _ s)

end Crypto.Secp256k1.Sign.RISCV64
