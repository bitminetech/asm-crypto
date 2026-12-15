import Proofs.Secp256k1ECDH.RISCVGate
import Proofs.BlsSecretKey.RISCVInput
import Proofs.X25519Invert.RISCV64Platform

namespace Crypto.Secp256k1.ECDH.RISCV64

open Crypto.Secp256k1.PublicKey (order valid orderWords orderWords_value limbOr limbOr_zero accept_limbs)

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.X25519.Invert.RISCV64 (Op execute)
open Crypto.Kzg.FrFromDigest (decodeWord digestWords digestAt digestValue digest_words_value scalar_load_word)
open AES128GHASH.RV64 (loadBE LoadRegs read_be_effect)

set_option maxRecDepth 15000
set_option maxHeartbeats 3500000

def loadLimb (dst : Reg) (offset : Nat) : List Op :=
  (loadBE dst 9#5 31#5 (BitVec.ofNat 64 offset)).map .core

def loadScalar : List Op :=
  ((loadLimb 17 0 ++ loadLimb 16 8) ++ loadLimb 15 16) ++ loadLimb 14 24

theorem scalar_load_bytes : span 21 88 = loadScalar := by decide +kernel

private theorem execute_append (left right : List Op) (s : CPU) :
    execute (left ++ right) s = execute right (execute left s) := by
  simp only [execute, List.foldl_append]

private theorem lift_run (ops : List Crypto.AES128CTR.RISCV64.Op) (s : CPU) :
    execute (ops.map Op.core) s = AES128GHASH.RV64.runDecoded ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => exact ih (i.step s)

structure ReadLimb (dest : Reg) (off : Nat) (s t : CPU) : Prop where
  word : t.reg dest = decodeWord s.mem (s.reg 9#5 + BitVec.ofNat 64 off)
  source : t.reg 9#5 = s.reg 9#5
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 74#64

theorem read_limb (s : CPU) (dest : Reg) (off : Nat) (layout : LoadRegs dest 9#5 31#5) :
    ReadLimb dest off s (execute (loadLimb dest off) s) := by
  have raw := read_be_effect s dest 9#5 31#5 (BitVec.ofNat 64 off) layout 7
  obtain ⟨word, ptr, mem, pc⟩ := raw
  rw [loadLimb, lift_run]
  exact ⟨word.trans (scalar_load_word _ _), ptr, mem, pc⟩

theorem keeps_register (ops : List Op) (s : CPU) (r : Reg)
    (safe : ops.all (fun op => !(op.registerTarget == some r)) = true) :
    (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op later ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r safe.1)

structure ScalarRead (s t : CPU) : Prop where
  words : scalarWords t = digestWords s.mem (s.reg 9#5)
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 296#64
  stack : t.reg 2#5 = s.reg 2#5
  input : t.reg 9#5 = s.reg 9#5
  output : t.reg 18#5 = s.reg 18#5
  link : t.reg 1#5 = s.reg 1#5

theorem read_scalar (s : CPU) : ScalarRead s (execute loadScalar s) := by
  let a := execute (loadLimb 17 0) s
  let b := execute (loadLimb 16 8) a
  let c := execute (loadLimb 15 16) b
  let t := execute (loadLimb 14 24) c
  have aa : ReadLimb 17#5 0 s a := read_limb s 17 0 (by constructor <;> decide +kernel)
  have bb : ReadLimb 16#5 8 a b := read_limb a 16 8 (by constructor <;> decide +kernel)
  have cc : ReadLimb 15#5 16 b c := read_limb b 15 16 (by constructor <;> decide +kernel)
  have last : ReadLimb 14#5 24 c t := read_limb c 14 24 (by constructor <;> decide +kernel)
  have finish : execute loadScalar s = t := by simp only [loadScalar, execute_append, a, b, c, t]
  have stack := keeps_register loadScalar s 2 (by decide +kernel)
  have arg := keeps_register loadScalar s 9 (by decide +kernel)
  have out := keeps_register loadScalar s 18 (by decide +kernel)
  have link := keeps_register loadScalar s 1 (by decide +kernel)
  have high : t.reg 17#5 = decodeWord s.mem (s.reg 9#5) :=
    (keeps_register _ c 17 (by decide +kernel)).trans ((keeps_register _ b 17 (by decide +kernel)).trans
      ((keeps_register _ a 17 (by decide +kernel)).trans (by simpa only [BitVec.add_zero] using aa.word)))
  have midHigh : t.reg 16#5 = decodeWord s.mem (s.reg 9#5 + 8#64) := by
    rw [(show t.reg 16#5 = c.reg 16#5 from keeps_register _ c 16 (by decide +kernel)),
      (show c.reg 16#5 = b.reg 16#5 from keeps_register _ b 16 (by decide +kernel)), bb.word, aa.source, aa.memory]
  have midLow : t.reg 15#5 = decodeWord s.mem (s.reg 9#5 + 16#64) := by
    rw [(show t.reg 15#5 = c.reg 15#5 from keeps_register _ c 15 (by decide +kernel)),
      cc.word, bb.source, aa.source, bb.memory, aa.memory]
  have low : t.reg 14#5 = decodeWord s.mem (s.reg 9#5 + 24#64) := by
    rw [last.word, cc.source, bb.source, aa.source, cc.memory, bb.memory, aa.memory]
  refine ⟨?_, finish.symm ▸ last.memory.trans (cc.memory.trans (bb.memory.trans aa.memory)), ?_, stack, arg, out, link⟩
  · rw [finish]
    simp only [scalarWords, digestWords, high, midHigh, midLow, low]
  · rw [finish, last.pc, cc.pc, bb.pc, aa.pc]
    simp only [BitVec.add_assoc]
    rfl

theorem read_scalar_value (s : CPU) : (scalarWords (execute loadScalar s)).value = digestValue (digestAt s.mem (s.reg 9#5)) :=
  (congrArg Crypto.P256.ModAdd.Words.value (read_scalar s).words).trans (digest_words_value _ _)

end Crypto.Secp256k1.ECDH.RISCV64
