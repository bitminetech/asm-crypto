import Proofs.Secp256k1Sign.RISCVPick
import Proofs.Secp256k1Sign.Copy

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Copy (dest source offset word written iterate)

set_option maxRecDepth 22000
set_option maxHeartbeats 5000000

def copyCode : List Op :=
  [scalar (.addi 6 6 (-8#64)) 2, scalar (.add 7 2 6) 4,
   scalar (.load .double 10 7 712) 4, scalar (.load .double 11 7 128) 4,
   scalar (.xor 10 10 11) 2, scalar (.and 10 10 5) 4, scalar (.xor 10 10 11) 2,
   scalar (.store .double 10 7 128) 4, scalar (.branch .ne 6 0 (-26#64)) 4]

theorem copy_bytes : span 708 9 = copyCode := by decide +kernel

private theorem select_lane (b : Bool) (x y : Addr) :
    ((x ^^^ y) &&& (0#64 - bit64 b)) ^^^ y = if b then x else y := by
  rw [BitVec.xor_comm x y,BitVec.xor_comm _ y]
  have same : bit64 b = BitVec.ofNat 64 b.toNat := by cases b <;> rfl
  rw [same]
  exact selectWord_eq b y x

structure CopyStep (s t : CPU) (b : Bool) (i : Nat) : Prop where
  memory : t.mem = s.mem.write64 (dest (s.reg 2) i) (word s.mem (s.reg 2) b i)
  cursor : t.reg 6 = offset i
  pc : t.pc = s.pc + if i = 0 then 30#64 else 0#64
  stack : t.reg 2 = s.reg 2
  mask : t.reg 5 = s.reg 5
  saved : ∀ r : Reg, 18#5 ≤ r → r ≤ 27#5 → t.reg r = s.reg r

private theorem back (i : Nat) : offset (i+1) + 18446744073709551608#64 = offset i := by
  rw [offset,offset,Nat.mul_succ,BitVec.ofNat_add,BitVec.add_assoc]
  simp

private def updated (s : CPU) (i : Nat) (v : Addr) : CPU :=
  let base := s.reg 2 + offset i
  let old := s.mem.read64 (dest (s.reg 2) i)
  let x := s.mem.read64 (source (s.reg 2) i)
  let regs := (((((s.put 6 (offset i)).put 7 base).put 10 x).put 11 old).put 10 v)
  {regs.write (s.mem.write64 (dest (s.reg 2) i) v) with
    pc := s.pc + if i = 0 then 30#64 else 0#64}

private theorem native_copy (s : CPU) (i : Nat) (hi : i < 8) (b : Bool)
    (cursor : s.reg 6 = offset (i+1)) (mask : s.reg 5 = 0#64 - bit64 b) :
    runOps copyCode s = updated s i (word s.mem (s.reg 2) b i) := by
  change s.regs[6] = offset (i+1) at cursor
  change s.regs[5] = 0#64 - bit64 b at mask
  have zero : (offset i = 0#64) ↔ i = 0 := by
    simp only [offset, ← BitVec.toNat_inj, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : 8 * i < 2^64)]
    omega
  have loc (a : Addr) : s.regs[2] + (offset i + a) = s.regs[2] + (a + offset i) := by
    rw [BitVec.add_comm (offset i)]
  have choose (a c : Addr) :
      ((s.mem.read64 a ^^^ s.mem.read64 c) &&& (-bit64 b)) ^^^ s.mem.read64 c =
        s.mem.read64 (if b then a else c) := by
    simpa only [BitVec.zero_sub, apply_ite s.mem.read64] using select_lane b (s.mem.read64 a) (s.mem.read64 c)
  simp (config := {decide := true}) [copyCode,runOps,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,
      Crypto.AES128CTR.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.write,CPU.reg,
      Crypto.RISCV64.Width.load,Crypto.RISCV64.Width.store,Crypto.RISCV64.Branch.taken,cursor,back,zero,
      updated,dest,source,word,BitVec.add_assoc,loc,mask,choose]
  split <;> simp [*]

theorem copy_step (s : CPU) (i : Nat) (hi : i < 8) (b : Bool)
    (cursor : s.reg 6 = offset (i+1)) (mask : s.reg 5 = 0#64 - bit64 b) :
    CopyStep s (runOps copyCode s) b i := by
  rw [native_copy s i hi b cursor mask]
  refine ⟨rfl, ?_, rfl, ?_, ?_, ?_⟩
  all_goals try
    intro r lo hi'
    have neq (n : Nat) (hn : n < 18) : r.toNat ≠ n := by bv_omega
  all_goals simp (config := {decide := true}) [updated,CPU.write,CPU.reg,CPU.put]
  simp (config := {decide := true}) [Ne.symm (neq 6 (by decide)),
    Ne.symm (neq 7 (by decide)), Ne.symm (neq 10 (by decide)), Ne.symm (neq 11 (by decide))]


theorem copy_step_public {s t : CPU} (pc : s.pc = t.pc)
    (stack : s.reg 2 = t.reg 2) (cursor : s.reg 6 = t.reg 6) :
    observations copyCode s = observations copyCode t := by
  have stackBits : s.regs[2] = t.regs[2] := stack
  have cursorBits : s.regs[6] = t.regs[6] := cursor
  simp (config := {decide := true}) [copyCode, observations, Op.accesses, Op.step, scalar,
    Crypto.Poly1305.RISCV64.scalar, Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.put, CPU.write,
    CPU.advance, CPU.reg, pc, stackBits, cursorBits]

end Crypto.Secp256k1.Sign.RISCV64
