import Proofs.Secp256k1Sign.RISCVNonce
import Proofs.Secp256k1ECDH.RISCVInput

namespace Crypto.Secp256k1.Sign.RISCV64
open ECDH.RISCV64 (keeps_register)
open Crypto.Secp256k1.PublicKey (valid orderWords)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.Kzg.FrFromDigest (decodeWord digestWords digestAt digestValue digest_words_value scalar_load_word)
open AES128GHASH.RV64 (loadBE LoadRegs read_be_effect)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

inductive Source where | key | hash | nonce

def Source.base : Source → Reg
  | .key => 9
  | .hash => 18
  | .nonce => 2

def Source.off : Source → Nat
  | .key | .hash => 0
  | .nonce => 88

def Source.address (src : Source) (s : CPU) := s.reg src.base + BitVec.ofNat 64 src.off

def loadLimb (src : Source) (dst : Reg) (offset : Nat) : List Op :=
  (loadBE dst src.base 31#5 (BitVec.ofNat 64 (src.off + offset))).map .core

def loadInput (src : Source) : List Op :=
  ((loadLimb src 17 0 ++ loadLimb src 16 8) ++ loadLimb src 15 16) ++ loadLimb src 14 24

theorem key_bytes : span 19 88 = loadInput .key := by decide +kernel
theorem hash_bytes : span 135 88 = loadInput .hash := by decide +kernel
theorem draw_bytes : span 469 88 = loadInput .nonce := by decide +kernel

private theorem execute_append (left right : List Op) (s : CPU) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

private theorem lift_run (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = AES128GHASH.RV64.runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (i.step s)

structure ReadLimb (src : Source) (dest : Reg) (off : Nat) (s t : CPU) : Prop where
  word : t.reg dest = decodeWord s.mem (src.address s + BitVec.ofNat 64 off)
  source : src.address t = src.address s
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 74#64

theorem read_limb (src : Source) (s : CPU) (dest : Reg) (off : Nat)
    (layout : LoadRegs dest src.base 31#5) :
    ReadLimb src dest off s (execute (loadLimb src dest off) s) := by
  have raw := read_be_effect s dest src.base 31#5 (BitVec.ofNat 64 (src.off + off)) layout 7
  obtain ⟨word, ptr, mem, pc⟩ := raw
  rw [loadLimb, lift_run, loadBE]
  refine ⟨?_, ?_, mem, pc⟩
  · rw [word, scalar_load_word, Source.address, BitVec.ofNat_add, BitVec.add_assoc]
  · rw [Source.address, ptr]; rfl

structure InputRead (src : Source) (s t : CPU) : Prop where
  words : scalarWords t = digestWords s.mem (src.address s)
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 296#64
  saved : ∀ r : Reg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 31 → t.reg r = s.reg r

theorem read_input (src : Source) (s : CPU) : InputRead src s (execute (loadInput src) s) := by
  let a := execute (loadLimb src 17 0) s
  let b := execute (loadLimb src 16 8) a
  let c := execute (loadLimb src 15 16) b
  let t := execute (loadLimb src 14 24) c
  have aa : ReadLimb src 17#5 0 s a := read_limb src s 17 0 (by cases src <;> constructor <;> decide +kernel)
  have bb : ReadLimb src 16#5 8 a b := read_limb src a 16 8 (by cases src <;> constructor <;> decide +kernel)
  have cc : ReadLimb src 15#5 16 b c := read_limb src b 15 16 (by cases src <;> constructor <;> decide +kernel)
  have last : ReadLimb src 14#5 24 c t := read_limb src c 14 24 (by cases src <;> constructor <;> decide +kernel)
  have finish : execute (loadInput src) s = t := by simp only [loadInput, execute_append, a, b, c, t]
  have high : t.reg 17#5 = decodeWord s.mem (src.address s) :=
    (keeps_register _ c 17 (by cases src <;> decide +kernel)).trans ((keeps_register _ b 17 (by cases src <;> decide +kernel)).trans
      ((keeps_register _ a 17 (by cases src <;> decide +kernel)).trans (by simpa only [BitVec.add_zero] using aa.word)))
  have midHigh : t.reg 16#5 = decodeWord s.mem (src.address s + 8#64) := by
    rw [(show t.reg 16#5 = c.reg 16#5 from keeps_register _ c 16 (by cases src <;> decide +kernel)),
      (show c.reg 16#5 = b.reg 16#5 from keeps_register _ b 16 (by cases src <;> decide +kernel)), bb.word, aa.source, aa.memory]
  have midLow : t.reg 15#5 = decodeWord s.mem (src.address s + 16#64) := by
    rw [(show t.reg 15#5 = c.reg 15#5 from keeps_register _ c 15 (by cases src <;> decide +kernel)),
      cc.word, bb.source, aa.source, bb.memory, aa.memory]
  have low : t.reg 14#5 = decodeWord s.mem (src.address s + 24#64) := by
    rw [last.word, cc.source, bb.source, aa.source, cc.memory, bb.memory, aa.memory]
  refine ⟨?_, finish.symm ▸ last.memory.trans (cc.memory.trans (bb.memory.trans aa.memory)), ?_, ?_⟩
  · rw [finish]
    simp only [scalarWords, digestWords, high, midHigh, midLow, low]
  · rw [finish, last.pc, cc.pc, bb.pc, aa.pc]
    simp only [BitVec.add_assoc]
    rfl

  · intro r h14 h15 h16 h17 h31
    have saved : ∀ r : Reg, r ≠ 14 → r ≠ 15 → r ≠ 16 → r ≠ 17 → r ≠ 31 →
        (loadInput src).all (fun op => !(op.registerTarget == some r)) = true := by
      cases src <;> decide +kernel
    exact keeps_register _ s r (saved r h14 h15 h16 h17 h31)

theorem input_value (src : Source) (s : CPU) :
    (scalarWords (execute (loadInput src) s)).value = digestValue (digestAt s.mem (src.address s)) :=
  (congrArg Crypto.P256.ModAdd.Words.value (read_input src s).words).trans (digest_words_value _ _)

theorem key_check_bytes : span 19 112 = loadInput .key ++ gate := by decide +kernel
theorem nonce_input_bytes : span 469 117 = loadInput .nonce ++ nonce := by decide +kernel

theorem input_operand (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    (scalarWords (execute (span 469 117) s)).value =
      (operand (digestValue (digestAt s.mem (Source.nonce.address s)))).val := by
  let t := execute (loadInput .nonce) s
  have input : InputRead .nonce s t := read_input _ _
  have n : wordsAt t (t.reg 25) = orderWords := by
    rw [input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa only [wordsAt, input.memory] using table
  rw [nonce_input_bytes, execute_append, (nonce_effect t n).words, safeWords_value, input_value]

theorem key_decision (s : CPU) (table : wordsAt s (s.reg 25) = orderWords) :
    let t := execute (span 19 112) s
    t.pc = s.pc + (if valid (digestValue (digestAt s.mem (s.reg 9))) then 390#64 else 3030#64) ∧
    t.reg 10 = 4#64 ∧ t.mem = s.mem ∧ t.reg 2 = s.reg 2 := by
  let a := execute (loadInput .key) s
  have input : InputRead .key s a := read_input _ _
  have n : wordsAt a (a.reg 25) = orderWords := by
    rw [input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide)]
    simpa only [wordsAt, input.memory] using table
  have test := test_scalar a n
  simp only [key_check_bytes, execute_append]
  refine ⟨?_, test.status, test.memory.trans input.memory, test.r2.trans
    (input.saved _ (by decide) (by decide) (by decide) (by decide) (by decide))⟩
  rw [test.pc, input.words, digest_words_value, input.pc]
  have loc : Source.key.address s = s.reg 9 := by simp [Source.address, Source.off, Source.base]
  rw [loc]
  split <;> simp [BitVec.add_assoc]

open Crypto.X25519.Invert.RISCV64 (observations observations_append public_fragment projectAll)
open Crypto.Poly1305.RISCV64 (publicPath PublicFlow)

theorem input_public (src : Source) {s t : CPU} (pc : s.pc = t.pc) (addr : s.reg src.base = t.reg src.base) :
    observations (loadInput src) s = observations (loadInput src) t := by
  have same : PublicFlow [src.base] s t := by
    refine ⟨pc, ?_⟩
    intro r hr
    simp only [List.mem_singleton] at hr
    exact hr.symm ▸ addr
  have cert : ((projectAll (loadInput src)).bind fun ops => publicPath ops [src.base]) = some [src.base] := by
    cases src <;> decide +kernel
  exact (public_fragment same cert).1

theorem draw_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2 = t.reg 2)
    (base : s.reg 25 = t.reg 25) :
    observations (span 469 117) s = observations (span 469 117) t := by
  have a := read_input .nonce s
  have b := read_input .nonce t
  rw [nonce_input_bytes, observations_append, observations_append, input_public .nonce pc sp]
  have same : (execute (loadInput .nonce) s).pc = (execute (loadInput .nonce) t).pc := by rw [a.pc,b.pc,pc]
  have order : (execute (loadInput .nonce) s).reg 25 = (execute (loadInput .nonce) t).reg 25 := by
    rw [a.saved _ (by decide) (by decide) (by decide) (by decide) (by decide),
      b.saved _ (by decide) (by decide) (by decide) (by decide) (by decide), base]
  rw [nonce_public same order]

end Crypto.Secp256k1.Sign.RISCV64
