import Proofs.Secp256k1Sign.MacHeader
import Proofs.Secp256k1Sign.RISCVMacCopy
import Proofs.Secp256k1Sign.RISCVBlocks

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 26000
set_option maxHeartbeats 4500000

def setupMac (kind : HeaderKind) : List Op :=
  [if kind = .update then scalar (.store .byte 6 2 120) 4
   else scalar (.addi 5 0 (if kind = .initial then 97 else 32)) 4,
   scalar (.store .double 5 2 80) 2,scalar (.addi 5 0 200) 4,scalar (.store .double 5 2 192) 2,
   scalar (.add 10 0 2) 2,scalar (.addi 11 2 64) 2,scalar (.addi 12 2 192) 2,scalar (.addi 13 2 392) 2]

def macKind (j : MacIndex) : HeaderKind :=
  if j.val = 0 then .update else .value

def setupIndex (j : MacIndex) : Nat := [402,419,452][j.val]'(by exact j.isLt)

def setupOffset (j : MacIndex) := site (macSite j) - 20

theorem setup_mac_bytes : ∀ j : MacIndex,
    span (setupIndex j) (setupMac (macKind j)).length = setupMac (macKind j) ∧
    (setupOffset j,setupIndex j,(setupMac (macKind j)).length) ∈ blocks ∧
    setupOffset j + 20 = site (macSite j) := by
  decide +kernel

structure MacPrepared (kind : HeaderKind) (s t : CPU) : Prop where
  memory : t.mem = prepareMac kind s.mem (s.reg 2) (s.reg 6) (s.reg 5)
  pc : t.pc = s.pc + 20#64
  stack : t.reg 2 = s.reg 2
  key : t.reg 10 = s.reg 2
  message : t.reg 11 = s.reg 2 + 64#64
  scratch : t.reg 12 = s.reg 2 + 192#64
  output : t.reg 13 = s.reg 2 + 392#64
  saved : ∀ r : Reg, r ≠ 5#5 → (r < 10#5 ∨ 13#5 < r) → t.reg r = s.reg r

theorem setup_mac_effect (kind : HeaderKind) (s : CPU) :
    MacPrepared kind s (runOps (setupMac kind) s) := by
  cases kind <;> constructor
  all_goals try
    intro r ne rng
    have n5 : 5 ≠ r.toNat := by bv_omega
    have n10 : 10 ≠ r.toNat := by bv_omega
    have n11 : 11 ≠ r.toNat := by bv_omega
    have n12 : 12 ≠ r.toNat := by bv_omega
    have n13 : 13 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [setupMac,prepareMac,HeaderKind.lengthWord,runOps,scalar,Op.step,Crypto.Poly1305.RISCV64.scalar,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.advance,CPU.reg,CPU.put,BitVec.add_assoc,CPU.write,Crypto.RISCV64.Width.store, *]

end Crypto.Secp256k1.Sign.RISCV64
