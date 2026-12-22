import Proofs.Secp256k1Verify.RISCVCallCode

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.X25519.Invert.RISCV64 (Op observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 20000
set_option maxHeartbeats 2400000

structure Entered (i : Fin 13) (base : Addr) (s t : CPU) : Prop where
  target : t.pc = base + destination (operation i)
  link : t.reg 1 = base + BitVec.ofNat 64 (site i) + 4#64
  memory : t.mem = s.mem
  saved : ∀ r : Reg, r ≠ 1#5 → t.reg r = s.reg r

def enter (i : Fin 13) (s : CPU) := runOps [transfer i] s

theorem transfer_effect (i : Fin 13) {s : CPU} {base : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 (site i)) : Entered i base s (enter i s) := by
  refine ⟨?_,?_,rfl,?_⟩
  all_goals try
    intro r h
    have ne : 1 ≠ r.toNat := by bv_omega
  all_goals simp (config := {decide := true}) [enter,transfer,Crypto.AES128CTR.RISCV64.aesCall,
    runOps,Op.step,Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.put,CPU.reg,CPU.advance, *]
  all_goals bv_omega

theorem transfer_public (i : Fin 13) {s t : CPU} (pc : s.pc = t.pc) :
    observations [transfer i] s = observations [transfer i] t := by
  simp [observations,pc,transfer,Op.accesses,Crypto.AES128CTR.RISCV64.aesCall,
    Crypto.AES128CTR.RISCV64.Op.accesses,Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses,Crypto.HMACSHA256.RISCV64.Op.accesses]

theorem transfer_replay (i : Fin 13) {s : CPU} {base : Addr}
    (pc : s.pc = base + BitVec.ofNat 64 (site i)) (code : Loaded (program base) s.mem)
    (exec : CodeGrants VerifyImage.RISCV64.instructions base s) :
    Replay (program base) s (observations [transfer i] s) (enter i s) :=
  fragment_replay (transfer_checked base i) pc code exec (show DataGrants [transfer i] s from ⟨rfl,trivial⟩)

end Crypto.Secp256k1.Verify.RISCV64
