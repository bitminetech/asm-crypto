import Proofs.Secp256k1Sign.RISCVSerialize

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Memory)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.ARM64.Imported (read8_write8 rev64_byte)
open Crypto.HMACSHA256.ARM64 (read64_byte)

set_option maxRecDepth 22000
set_option maxHeartbeats 3600000

def rSetup : List Op :=
  [scalar (.addi 6 2 160) 4,scalar (.add 7 0 19) 2,scalar (.addi 29 19 32) 4]

def rByte (i : Nat) : List Op :=
  [scalar (.load .byte 28 6 (BitVec.ofNat 64 (7 - i))) 4,
   scalar (.store .byte 28 7 (BitVec.ofNat 64 i)) 4]

def rWord := (List.range 8).flatMap rByte

def rStart : List Op := [scalar (.addi 6 6 (-8#64)) 2]
def rEnd : List Op := [scalar (.addi 7 7 8) 2,scalar (.branch .ne 7 29 (-68#64)) 4]
def rLoop := (rStart ++ rWord) ++ rEnd

theorem reverse_bytes : span 745 3 = rSetup ∧ span 748 19 = rLoop := by decide +kernel

def Apart (src dst : Addr) : Prop :=
  ∀ i : Fin 8, 8 ≤ (src + BitVec.ofNat 64 i.val - dst).toNat

private theorem untouched (m : Memory) (p v q : Addr) (n : Nat) (h : n ≤ (q-p).toNat) :
    (writeWordPrefix m p v n).read8 q = m.read8 q := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have diff : q ≠ p + BitVec.ofNat 64 n := by
      intro e
      rw [e, show p + BitVec.ofNat 64 n - p = BitVec.ofNat 64 n by bv_omega,BitVec.toNat_ofNat] at h
      have := Nat.mod_le n (2^64)
      omega
    rw [writeWordPrefix,read8_write8,if_neg diff,ih (by omega)]

private theorem byte_effect (s : CPU) (i : Nat) :
    let t := runOps (rByte i) s
    t.mem = s.mem.write8 (s.reg 7 + BitVec.ofNat 64 i)
      (s.mem.read8 (s.reg 6 + BitVec.ofNat 64 (7 - i))) ∧
    t.pc = s.pc + 8#64 ∧ (∀ r : Reg, r ≠ 28#5 → t.reg r = s.reg r) := by
  let x := (s.mem.read8 (s.reg 6 + BitVec.ofNat 64 (7 - i))).setWidth 64
  let u := (s.advance 4).put 28 x
  have shape : runOps (rByte i) s =
      (u.advance 4).write (s.mem.write8 (u.reg 7 + BitVec.ofNat 64 i) ((u.reg 28).setWidth 8)) := rfl
  dsimp only
  rw [shape]
  refine ⟨?_,?_,?_⟩
  · simp (config := {decide := true}) [u,x,Crypto.RISCV64.reg_put]
  · simp [u,BitVec.add_assoc]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r; exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [u,Crypto.RISCV64.reg_put,zero,keep]

attribute [local irreducible] runOps

private theorem reverse_prefix (s : CPU) (sep : Apart (s.reg 6) (s.reg 7)) (n : Nat) (hn : n ≤ 8) :
    let t := runOps ((List.range n).flatMap rByte) s
    t.mem = writeWordPrefix s.mem (s.reg 7) (Arm64.rev64 (s.mem.read64 (s.reg 6))) n ∧
    t.pc = s.pc + BitVec.ofNat 64 (8*n) ∧ (∀ r : Reg, r ≠ 28#5 → t.reg r = s.reg r) := by
  induction n with
  | zero => simp [runOps,writeWordPrefix]
  | succ n ih =>
    let prior := runOps ((List.range n).flatMap rByte) s
    obtain ⟨mem,pc,regs⟩ := ih (by omega)
    obtain ⟨stored,after,final⟩ := byte_effect prior n
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton,run_append]
    refine ⟨?_,?_,fun r h => (final r h).trans (regs r h)⟩
    · change (runOps (rByte n) prior).mem = _
      have shift : (Arm64.rev64 (s.mem.read64 (s.reg 6))).extractLsb' (8*n) 8 =
          s.mem.read8 (s.reg 6 + BitVec.ofNat 64 (7 - n)) :=
        (rev64_byte _ ⟨n,by omega⟩).trans (read64_byte _ _ ⟨7 - n,by omega⟩)
      rw [stored, show prior.mem = _ from mem, regs 6 (by decide),regs 7 (by decide),writeWordPrefix,shift]
      rw [untouched _ _ _ _ n (Nat.le_trans (by omega : n ≤ 8) (sep ⟨7 - n,by omega⟩))]
    · rw [after,show prior.pc = _ from pc,BitVec.add_assoc,Nat.mul_succ,BitVec.ofNat_add]

theorem reverse_word (s : CPU) (sep : Apart (s.reg 6) (s.reg 7)) :
    let t := runOps rWord s
    t.mem = s.mem.write64 (s.reg 7) (Arm64.rev64 (s.mem.read64 (s.reg 6))) ∧
    t.pc = s.pc + 64#64 ∧ (∀ r : Reg, r ≠ 28#5 → t.reg r = s.reg r) := by
  have bytes (m : Memory) (a v : Addr) : writeWordPrefix m a v 8 = m.write64 a v := rfl
  simpa only [rWord,bytes] using reverse_prefix s sep 8 (by decide)

theorem reverse_public {s t : CPU} (pc : s.pc = t.pc) (src : s.reg 6 = t.reg 6)
    (dst : s.reg 7 = t.reg 7) :
    observations rLoop s = observations rLoop t := by
  change s.regs[6] = t.regs[6] at src
  change s.regs[7] = t.regs[7] at dst
  simp (config := {decide := true}) [rLoop,rStart,rWord,rByte,rEnd,List.range_succ,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,pc,dst,src]

end Crypto.Secp256k1.Sign.RISCV64
