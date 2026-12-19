import Proofs.Secp256k1Verify.RISCVDecoded

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.Secp256k1.PublicKey (generator)

set_option maxRecDepth 30000
set_option maxHeartbeats 4200000

open Crypto.RISCV64 (Access Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded checkFragment)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op scalar DataGrants observations observations_append dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Sign.RISCV64 (run_append)

def keyGate : List Op := [scalar (.branch .ne 10 0 1732) 4]

structure Branch (s t : CPU) : Prop where
  pc : t.pc = s.pc + if s.reg 10 = 0#64 then 4#64 else 1732#64
  regs : t.regs = s.regs
  mem : t.mem = s.mem

theorem branch (s : CPU) : Branch s (runOps keyGate s) := by
  by_cases h : s.regs[10] = 0#64
  all_goals constructor
  all_goals simp (config := {decide := true}) [keyGate,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,
    Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,Crypto.RISCV64.Branch.taken,
    CPU.reg,CPU.advance,CPU.put,h]

def tested (s : CPU) := runOps keyGate s

theorem keyGate_bytes : span 23 1 = keyGate := by decide +kernel

theorem keyGate_checked (base : BitVec 64) :
    checkFragment (program base) () 80 keyGate = true := by
  change checkFragment (program 0) () 80 keyGate = true
  decide +kernel

structure KeyStart (base : BitVec 64) (u : CPU) : Prop where
  pc : u.pc = base + 80#64
  image : Loaded (program base) u.mem
  exec : CodeGrants VerifyImage.RISCV64.instructions base u

variable {base s t}

theorem test_eq (s : CPU) : Branch s (tested s) := branch s

theorem KeyStart.replay (h : KeyStart base s) :
    Replay (program base) s (observations keyGate s) (tested s) := by
  exact fragment_replay (keyGate_checked base) h.pc h.image h.exec ⟨rfl,trivial⟩

theorem KeyStart.public (h : KeyStart base s) (g : KeyStart base t) :
    observations keyGate s = observations keyGate t := by
  change [[Access.fetch s.pc 4]] = [[Access.fetch t.pc 4]]
  rw [h.pc,g.pc]

end Crypto.Secp256k1.Verify.RISCV64
