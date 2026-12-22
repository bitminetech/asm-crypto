import Proofs.Secp256k1Sign.RISCVLow
import Proofs.Secp256k1Sign.Serialize
import Proofs.ARM64.ImportedPaddingFinish

namespace Crypto.Secp256k1.Sign.RISCV64.SeedWrite
open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations observations_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.ARM64 (writeWords)
open Crypto.Secp256k1.PublicKey.ARM64 (outputWord)

set_option maxRecDepth 24000
set_option maxHeartbeats 4200000

def emitByte (src : Reg) (base i : Nat) : List Op :=
  [scalar (.srli 31 src (BitVec.ofNat 6 (8 * (7 - i)))) 4,
    scalar (.store .byte 31 2 (BitVec.ofNat 64 (base + i))) 4]

def emitWord (src : Reg) (base : Nat) : List Op := (List.range 8).flatMap (emitByte src base)

private theorem rev_byte (value : BitVec 64) (i : Fin 8) :
    (value >>> (BitVec.ofNat 6 (8 * (7 - i.val))).toNat).setWidth 8 =
      (Arm64.rev64 value).extractLsb' (8 * i.val) 8 := by
  rw [Crypto.ARM64.Imported.rev64_byte, BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega)]

private theorem store_byte_effect (s : CPU) (src : Reg) (base i : Nat) :
    let shifted := s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
    let out := runOps (emitByte src base i) s
    out.mem = s.mem.write8 (s.reg 2#5 + BitVec.ofNat 64 (base + i)) (shifted.setWidth 8) ∧
    out.pc = s.pc + 8#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  let shifted := s.reg src >>> (BitVec.ofNat 6 (8 * (7 - i))).toNat
  let afterShift := (s.advance 4).put 31#5 shifted
  have shape : runOps (emitByte src base i) s =
      (afterShift.advance 4).write (s.mem.write8 (afterShift.reg 2#5 + BitVec.ofNat 64 (base + i)) ((afterShift.reg 31#5).setWidth 8)) := rfl
  dsimp only
  rw [shape]
  refine ⟨?_, ?_, ?_⟩
  · simp (config := {decide := true}) [afterShift, shifted, Crypto.RISCV64.reg_put]
  · simp [afterShift, BitVec.add_assoc]
  · intro r keep
    by_cases zero : r = 0#5
    · subst r
      exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero s).symm
    · simp [afterShift, Crypto.RISCV64.reg_put, zero, keep]

def writeWordPrefix (m : Crypto.RISCV64.Memory) (dst value : BitVec 64) : Nat → Crypto.RISCV64.Memory
  | 0 => m
  | i + 1 => (writeWordPrefix m dst value i).write8 (dst + BitVec.ofNat 64 i) (value.extractLsb' (8 * i) 8)

attribute [local irreducible] runOps

private theorem emit_prefix (s : CPU) (src : Reg) (base n : Nat)
    (index : n ≤ 8) (keep : src ≠ 31#5) :
    let out := runOps ((List.range n).flatMap (emitByte src base)) s
    out.mem = writeWordPrefix s.mem (s.reg 2#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg src)) n ∧
    out.pc = s.pc + BitVec.ofNat 64 (8 * n) ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  induction n with
  | zero =>
    have nil (t : CPU) : runOps [] t = t := by simp only [runOps, List.foldl_nil]
    simp [List.range_zero, List.flatMap_nil, nil, writeWordPrefix]
  | succ n ih =>
    let prior := runOps ((List.range n).flatMap (emitByte src base)) s
    obtain ⟨mem, pc, regs⟩ := ih (by omega)
    obtain ⟨stored, after, final⟩ := store_byte_effect prior src base n
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, run_append]
    refine ⟨?_, ?_, fun r away => (final r away).trans (regs r away)⟩
    · change (runOps (emitByte src base n) prior).mem = _
      rw [stored, show prior.mem = _ from mem, regs 2#5 (by decide), regs src keep, writeWordPrefix,
        BitVec.ofNat_add, BitVec.add_assoc]
      have byte := rev_byte (s.reg src) ⟨n, by omega⟩
      rw [show (s.reg src >>> (BitVec.ofNat 6 (8 * (7 - n))).toNat).setWidth 8 = _ from byte]
    · rw [after, show prior.pc = _ from pc, BitVec.add_assoc, Nat.mul_succ, BitVec.ofNat_add]

theorem emit_word_effect (s : CPU) (src : Reg) (base : Nat) (keep : src ≠ 31#5) :
    let out := runOps (emitWord src base) s
    out.mem = s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 base) (Arm64.rev64 (s.reg src)) ∧
    out.pc = s.pc + 64#64 ∧ (∀ r : Reg, r ≠ 31#5 → out.reg r = s.reg r) := by
  have result := emit_prefix s src base 8 (by decide) keep
  have bytes (m : Crypto.RISCV64.Memory) (a v : BitVec 64) : writeWordPrefix m a v 8 = m.write64 a v := rfl
  simpa only [emitWord, bytes] using result


def emit : List Op :=
  ((emitWord 17 153 ++ emitWord 16 161) ++ emitWord 15 169) ++ emitWord 14 177

theorem emit_bytes : span 261 64 = emit := by decide +kernel

structure Written (s t : CPU) : Prop where
  memory : t.mem = writeWords s.mem (s.reg 2 + 153#64) (outputWord (scalarWords s)) 4
  saved : ∀ r, r ≠ 31#5 → t.reg r = s.reg r
  pc : t.pc = s.pc + 256#64

theorem emit_effect (s : CPU) : Written s (runOps emit s) := by
  let a := runOps (emitWord 17 153) s
  let b := runOps (emitWord 16 161) a
  let c := runOps (emitWord 15 169) b
  obtain ⟨ma,pa,ra⟩ := emit_word_effect s 17 153 (by decide)
  obtain ⟨mb,pb,rb⟩ := emit_word_effect a 16 161 (by decide)
  obtain ⟨mc,pc,rc⟩ := emit_word_effect b 15 169 (by decide)
  obtain ⟨md,pd,rd⟩ := emit_word_effect c 14 177 (by decide)
  rw [emit, run_append, run_append, run_append]
  refine ⟨?_,fun r h => (rd r h).trans ((rc r h).trans ((rb r h).trans (ra r h))),?_⟩
  · refine md.trans ?_
    simp (config := {decide := true}) [show c.mem = _ from mc, show b.mem = _ from mb, show a.mem = _ from ma,
      show ∀ r, r ≠ 31#5 → c.reg r = b.reg r from rc,
      show ∀ r, r ≠ 31#5 → b.reg r = a.reg r from rb,
      show ∀ r, r ≠ 31#5 → a.reg r = s.reg r from ra,
      writeWords,outputWord,scalarWords,BitVec.add_assoc]
  · refine pd.trans ?_
    simp [show c.pc = _ from pc,show b.pc = _ from pb,show a.pc = _ from pa,BitVec.add_assoc]

theorem emit_output (s : CPU) :
    Emitted s.mem (runOps emit s).mem (s.reg 2 + 153#64) (scalarWords s) := by
  rw [(emit_effect s).memory]
  exact emitted_words _ _ _

private theorem word_public (r : Reg) (off : Nat) {s t : CPU} (pc : s.pc = t.pc)
    (dst : s.reg 2 = t.reg 2) :
    observations (emitWord r off) s = observations (emitWord r off) t := by
  change s.regs[2] = t.regs[2] at dst
  simp (config := {decide := true}) [emitWord,emitByte,List.range_succ,observations,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.write,CPU.reg,pc,dst]

attribute [local irreducible] observations

theorem emit_public {s t : CPU} (pc : s.pc = t.pc) (dst : s.reg 2 = t.reg 2) :
    observations emit s = observations emit t := by
  have pair {r : Reg} (off : Nat) (h : r ≠ 31#5) {u v : CPU}
      (hp : u.pc = v.pc) (hd : u.reg 2 = v.reg 2) :
      (runOps (emitWord r off) u).pc = (runOps (emitWord r off) v).pc ∧
      (runOps (emitWord r off) u).reg 2 = (runOps (emitWord r off) v).reg 2 := by
    obtain ⟨_,p,a⟩ := emit_word_effect u r off h
    obtain ⟨_,q,b⟩ := emit_word_effect v r off h
    rw [p,q,hp,a _ (by decide),b _ (by decide)]
    exact ⟨rfl,hd⟩
  have a := pair (r := 17) 153 (by decide) pc dst
  have b := pair (r := 16) 161 (by decide) a.1 a.2
  have c := pair (r := 15) 169 (by decide) b.1 b.2
  simp only [emit,observations_append,run_append,word_public _ _ pc dst,word_public _ _ a.1 a.2,
    word_public _ _ b.1 b.2,word_public _ _ c.1 c.2]

end Crypto.Secp256k1.Sign.RISCV64.SeedWrite
