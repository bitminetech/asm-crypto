import Proofs.KzgFrFromDigest.RISCVCode
import Proofs.KzgFrFromDigest.Encoding
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Kzg.FrFromDigest.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.P256.ModAdd (Words)
open AES128GHASH.RV64 (LoadRegs loadBE read_be_effect)

abbrev Lift := Crypto.AES128CTR.RISCV64.Op.core

private theorem lift_run (ops : List Op) (s : CPU) :
    AES128GHASH.RV64.runDecoded (ops.map Lift) s = execute ops s := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih =>
    change AES128GHASH.RV64.runDecoded (tail.map Lift) (i.step s) = execute tail (i.step s)
    exact ih _

structure WordEffect (dest : Reg) (off : Nat) (s t : CPU) (sourceReg : Reg := 11) : Prop where
  word : t.reg dest = FrFromDigest.decodeWord s.mem (s.reg sourceReg + BitVec.ofNat 64 off)
  source : t.reg sourceReg = s.reg sourceReg
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 74#64

set_option maxRecDepth 15000 in
set_option maxHeartbeats 3500000 in
theorem decode_word_effect_from (s : CPU) (sourceReg dest : Reg) (off : Nat)
    (layout : LoadRegs dest sourceReg 31#5)
    (shape : (decodeWord dest off sourceReg).map Lift = loadBE dest sourceReg 31#5 (BitVec.ofNat 64 off)) :
    WordEffect dest off s (execute (decodeWord dest off sourceReg) s) sourceReg := by
  have result := read_be_effect s dest sourceReg 31#5 (BitVec.ofNat 64 off) layout 7
  have listShape : AES128GHASH.RV64.loadStart dest sourceReg (BitVec.ofNat 64 off) ++
      AES128GHASH.RV64.loadSuffix dest sourceReg 31#5 (BitVec.ofNat 64 off) 7 = (decodeWord dest off sourceReg).map Lift :=
    shape.symm
  rw [listShape, lift_run] at result
  rcases result with ⟨word, ptr, mem, pc⟩
  exact ⟨word.trans (scalar_load_word _ _), ptr, mem, pc⟩


theorem decode_word_keeps_from (s : CPU) (sourceReg dest r : Reg) (off : Nat)
    (safe : (decodeWord dest off sourceReg).all (fun op => !(op.target == some r)) = true) :
    (execute (decodeWord dest off sourceReg) s).reg r = s.reg r := by
  generalize decodeWord dest off sourceReg = ops at safe ⊢
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
    exact (ih (op.step s) safe.2).trans (op.keeps_register s r safe.1)

theorem decode_word_effect (s : CPU) (dest : Reg) (off : Nat)
    (layout : LoadRegs dest 11#5 31#5)
    (shape : (decodeWord dest off).map Lift = loadBE dest 11#5 31#5 (BitVec.ofNat 64 off)) :
    WordEffect dest off s (execute (decodeWord dest off) s) :=
  decode_word_effect_from s 11 dest off layout shape

theorem decode_word_keeps (s : CPU) (dest r : Reg) (off : Nat)
    (safe : (decodeWord dest off).all (fun op => !(op.target == some r)) = true) :
    (execute (decodeWord dest off) s).reg r = s.reg r :=
  decode_word_keeps_from s 11 dest r off safe

def inputValues (s : CPU) : Words := ⟨s.reg 12#5, s.reg 13#5, s.reg 14#5, s.reg 15#5⟩

structure InputEffect (s t : CPU) : Prop where
  words : inputValues t = digestWords s.mem (s.reg 10#5)
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 296#64
  stack : t.reg 2#5 = s.reg 2#5
  result : t.reg 11#5 = s.reg 11#5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4500000 in
theorem input_effect (s : CPU) : InputEffect s (execute inputLoads s) := by
  let a := execute (decodeWord 12 24 10) s
  let b := execute (decodeWord 13 16 10) a
  let c := execute (decodeWord 14 8 10) b
  let t := execute (decodeWord 15 0 10) c
  have ha := decode_word_effect_from s 10 12 24 (by constructor <;> decide +kernel) (by decide +kernel)
  have hb := decode_word_effect_from a 10 13 16 (by constructor <;> decide +kernel) (by decide +kernel)
  have hc := decode_word_effect_from b 10 14 8 (by constructor <;> decide +kernel) (by decide +kernel)
  have hd := decode_word_effect_from c 10 15 0 (by constructor <;> decide +kernel) (by decide +kernel)
  have keepDst (r : Reg) (safeA : (decodeWord 12 24 10).all (fun op => !(op.target == some r)) = true)
      (safeB : (decodeWord 13 16 10).all (fun op => !(op.target == some r)) = true)
      (safeC : (decodeWord 14 8 10).all (fun op => !(op.target == some r)) = true)
      (safeD : (decodeWord 15 0 10).all (fun op => !(op.target == some r)) = true) :
      t.reg r = s.reg r :=
    (decode_word_keeps_from c 10 15 r 0 safeD).trans ((decode_word_keeps_from b 10 14 r 8 safeC).trans
      ((decode_word_keeps_from a 10 13 r 16 safeB).trans (decode_word_keeps_from s 10 12 r 24 safeA)))
  have low : t.reg 12#5 = FrFromDigest.decodeWord s.mem (s.reg 10#5 + 24#64) :=
    (decode_word_keeps_from c 10 15 12 0 (by decide +kernel)).trans ((decode_word_keeps_from b 10 14 12 8 (by decide +kernel)).trans
      ((decode_word_keeps_from a 10 13 12 16 (by decide +kernel)).trans ha.word))
  have lower : t.reg 13#5 = FrFromDigest.decodeWord s.mem (s.reg 10#5 + 16#64) := by
    rw [show t.reg 13#5 = b.reg 13#5 from
      (decode_word_keeps_from c 10 15 13 0 (by decide +kernel)).trans (decode_word_keeps_from b 10 14 13 8 (by decide +kernel))]
    exact hb.word.trans (congrArg₂ FrFromDigest.decodeWord ha.memory (congrArg (· + 16#64) ha.source))
  have upper : t.reg 14#5 = FrFromDigest.decodeWord s.mem (s.reg 10#5 + 8#64) := by
    rw [show t.reg 14#5 = c.reg 14#5 from decode_word_keeps_from c 10 15 14 0 (by decide +kernel)]
    exact hc.word.trans (congrArg₂ FrFromDigest.decodeWord (hb.memory.trans ha.memory)
      (congrArg (· + 8#64) (hb.source.trans ha.source)))
  have high : t.reg 15#5 = FrFromDigest.decodeWord s.mem (s.reg 10#5) := by
    have arg : c.reg 10#5 + BitVec.ofNat 64 0 = s.reg 10#5 := by
      simpa using hc.source.trans (hb.source.trans ha.source)
    exact hd.word.trans (congrArg₂ FrFromDigest.decodeWord (hc.memory.trans (hb.memory.trans ha.memory)) arg)
  rw [inputLoads, execute_append, execute_append, execute_append]
  change InputEffect s t
  refine ⟨?_, hd.memory.trans (hc.memory.trans (hb.memory.trans ha.memory)), ?_,
    keepDst 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    keepDst 11 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · simp only [inputValues, digestWords, low, lower, upper, high]
  · calc
      t.pc = c.pc + 74#64 := hd.pc
      _ = b.pc + 74#64 + 74#64 := congrArg (· + 74#64) hc.pc
      _ = a.pc + 74#64 + 74#64 + 74#64 := congrArg (fun p => p + 74#64 + 74#64) hb.pc
      _ = s.pc + 296#64 := by rw [show a.pc = s.pc + 74#64 from ha.pc]; simp only [BitVec.add_assoc]; rfl


end Crypto.Kzg.FrFromDigest.RISCV64
