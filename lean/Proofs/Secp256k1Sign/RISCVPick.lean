import Proofs.Secp256k1Sign.Pick
import Proofs.Secp256k1Sign.RISCVReduction

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.Secp256k1.PublicKey (limbOr)

set_option maxRecDepth 22000
set_option maxHeartbeats 4500000

def qualify (isR : Bool) : List Op :=
  let r : Reg := if isR then 10 else 5
  let out : Reg := if isR then 23 else 5
  [scalar (.or r 14 15) 4, scalar (.or r r 16) 4, scalar (.or r r 17) 4,
    .core (.core (.sltu out 0 r))]

def pick : List Op :=
  [scalar (.and 22 22 23) 4, scalar (.and 22 22 5) 4, .core (.xorImmediate 6 20 1),
   scalar (.and 22 22 6) 4, scalar (.or 20 20 22) 4,
   .core (.core (.core (.core (.sub 5 0 22)))), scalar (.addi 6 0 64) 4]

theorem pick_bytes : span 635 4 = qualify true ∧ span 697 11 = qualify false ++ pick := by
  decide +kernel

private theorem snez (a : Addr) :
    (if 0 < a.toNat then 1#64 else 0#64) = bit64 (a != 0#64) := by
  have iff : 0 < a.toNat ↔ a ≠ 0#64 := by
    rw [Nat.pos_iff_ne_zero, ne_eq, ne_eq, ← BitVec.toNat_inj, BitVec.toNat_zero]
  simp only [bit64, bne_iff_ne, iff]
  rfl

structure Qualified (s t : CPU) (isR : Bool) : Prop where
  flag : t.reg (if isR then 23 else 5) = bit64 (nonzero (scalarWords s))
  words : scalarWords t = scalarWords s
  pc : t.pc = s.pc + 16#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  prior : isR = false → t.reg 23 = s.reg 23
  nonce : t.reg 22 = s.reg 22
  full : t.reg 20 = s.reg 20
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem qualify_effect (isR : Bool) (s : CPU) : Qualified s (runOps (qualify isR) s) isR := by
  cases isR <;> constructor
  all_goals simp (config := {decide := true})
    [qualify,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,scalarWords,nonzero,limbOr,
      BitVec.add_assoc,-BitVec.toNat_or,snez]

private theorem flag_and (a b : Bool) : bit64 a &&& bit64 b = bit64 (a && b) := by
  cases a <;> cases b <;> decide

private theorem flag_or (a b : Bool) : bit64 a ||| bit64 b = bit64 (a || b) := by
  cases a <;> cases b <;> decide

private theorem flag_flip (a : Bool) : bit64 a ^^^ 1#64 = bit64 (!a) := by
  cases a <;> decide

structure Picked (s t : CPU) (old fresh : Bool) : Prop where
  take : t.reg 22 = bit64 (fresh && !old)
  full : t.reg 20 = bit64 (old || (fresh && !old))
  mask : t.reg 5 = 0#64 - bit64 (fresh && !old)
  count : t.reg 6 = 64#64
  pc : t.pc = s.pc + 28#64
  memory : t.mem = s.mem
  stack : t.reg 2 = s.reg 2
  output : t.reg 19 = s.reg 19
  counter : t.reg 21 = s.reg 21
  pool : t.reg 25 = s.reg 25

theorem pick_effect (s : CPU) (old nonce r z : Bool) (full : s.reg 20 = bit64 old)
    (valid : s.reg 22 = bit64 nonce) (rr : s.reg 23 = bit64 r) (ss : s.reg 5 = bit64 z) :
    Picked s (runOps pick s) old (nonce && r && z) := by
  change s.regs[20] = bit64 old at full
  change s.regs[22] = bit64 nonce at valid
  change s.regs[23] = bit64 r at rr
  change s.regs[5] = bit64 z at ss
  constructor
  all_goals simp (config := {decide := true})
    [pick,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,Crypto.Poly1305.RISCV64.Op.step,
      Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.AES128CTR.RISCV64.Op.step,
      Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,BitVec.add_assoc,
      full,valid,rr,ss,flag_and,flag_or,flag_flip]

theorem pick_public {s t : CPU} (pc : s.pc = t.pc) :
    observations (qualify true) s = observations (qualify true) t ∧
    observations (qualify false ++ pick) s = observations (qualify false ++ pick) t := by
  simp (config := {decide := true}) [qualify,pick,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,pc]

end Crypto.Secp256k1.Sign.RISCV64
