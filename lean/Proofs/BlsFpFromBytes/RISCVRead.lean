import Proofs.BlsFpFromBytes.RISCVCompare
import Proofs.KzgFrFromDigest.RISCVRead
import Proofs.BlsFpToBytes.Reversal
import Proofs.BlsFpMul.RISCVExit

namespace Crypto.BlsFpFromBytes.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.X25519.Add.RISCV64 (execute_append)
open Crypto.BlsFpNeg (Words)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpToBytes (reverseWords)
open Crypto.Kzg.FrFromDigest.RISCV64 (decodeWord decode_word_effect decode_word_keeps)

private abbrev beWord := Crypto.Kzg.FrFromDigest.decodeWord

structure ReadResult (s t : CPU) : Prop where
  words : inputRegs t = reverseWords (readLimbs s.mem (s.reg 11#5))
  memory : t.mem = s.mem
  pc : t.pc = s.pc + 444#64
  stack : t.reg 2#5 = s.reg 2#5
  output : t.reg 9#5 = s.reg 9#5

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem input_effect (s : CPU) : ReadResult s (execute inputLoads s) := by
  let a := execute (decodeWord 12 40) s
  let b := execute (decodeWord 13 32) a
  let c := execute (decodeWord 14 24) b
  let d := execute (decodeWord 15 16) c
  let e := execute (decodeWord 16 8) d
  let t := execute (decodeWord 17 0) e
  have ha := decode_word_effect s 12 40 (by constructor <;> decide +kernel) (by decide +kernel)
  have hb := decode_word_effect a 13 32 (by constructor <;> decide +kernel) (by decide +kernel)
  have hc := decode_word_effect b 14 24 (by constructor <;> decide +kernel) (by decide +kernel)
  have hd := decode_word_effect c 15 16 (by constructor <;> decide +kernel) (by decide +kernel)
  have he := decode_word_effect d 16 8 (by constructor <;> decide +kernel) (by decide +kernel)
  have ht := decode_word_effect e 17 0 (by constructor <;> decide +kernel) (by decide +kernel)
  have keep (r : Reg)
      (ka : (decodeWord 12 40).all (fun op => !(op.target == some r)) = true)
      (kb : (decodeWord 13 32).all (fun op => !(op.target == some r)) = true)
      (kc : (decodeWord 14 24).all (fun op => !(op.target == some r)) = true)
      (kd : (decodeWord 15 16).all (fun op => !(op.target == some r)) = true)
      (ke : (decodeWord 16 8).all (fun op => !(op.target == some r)) = true)
      (kt : (decodeWord 17 0).all (fun op => !(op.target == some r)) = true) :
      t.reg r = s.reg r :=
    (decode_word_keeps e 17 r 0 kt).trans ((decode_word_keeps d 16 r 8 ke).trans
      ((decode_word_keeps c 15 r 16 kd).trans ((decode_word_keeps b 14 r 24 kc).trans
      ((decode_word_keeps a 13 r 32 kb).trans (decode_word_keeps s 12 r 40 ka)))))
  have aMem : a.mem = s.mem := ha.memory
  have bMem : b.mem = s.mem := hb.memory.trans aMem
  have cMem : c.mem = s.mem := hc.memory.trans bMem
  have dMem : d.mem = s.mem := hd.memory.trans cMem
  have eMem : e.mem = s.mem := he.memory.trans dMem
  have aInput : a.reg 11#5 = s.reg 11#5 := ha.source
  have bInput : b.reg 11#5 = s.reg 11#5 := hb.source.trans aInput
  have cInput : c.reg 11#5 = s.reg 11#5 := hc.source.trans bInput
  have dInput : d.reg 11#5 = s.reg 11#5 := hd.source.trans cInput
  have eInput : e.reg 11#5 = s.reg 11#5 := he.source.trans dInput
  have low : t.reg 12#5 = beWord s.mem (s.reg 11#5 + 40#64) :=
    (decode_word_keeps e 17 12 0 (by decide +kernel)).trans ((decode_word_keeps d 16 12 8 (by decide +kernel)).trans
      ((decode_word_keeps c 15 12 16 (by decide +kernel)).trans ((decode_word_keeps b 14 12 24 (by decide +kernel)).trans
      ((decode_word_keeps a 13 12 32 (by decide +kernel)).trans ha.word))))
  have lower : t.reg 13#5 = beWord s.mem (s.reg 11#5 + 32#64) := by
    have reg : t.reg 13#5 = b.reg 13#5 :=
      (decode_word_keeps e 17 13 0 (by decide +kernel)).trans ((decode_word_keeps d 16 13 8 (by decide +kernel)).trans
        ((decode_word_keeps c 15 13 16 (by decide +kernel)).trans (decode_word_keeps b 14 13 24 (by decide +kernel))))
    exact reg.trans (hb.word.trans (congrArg₂ beWord aMem (congrArg (· + 32#64) aInput)))
  have middleLow : t.reg 14#5 = beWord s.mem (s.reg 11#5 + 24#64) := by
    have reg : t.reg 14#5 = c.reg 14#5 :=
      (decode_word_keeps e 17 14 0 (by decide +kernel)).trans ((decode_word_keeps d 16 14 8 (by decide +kernel)).trans
        (decode_word_keeps c 15 14 16 (by decide +kernel)))
    exact reg.trans (hc.word.trans (congrArg₂ beWord bMem (congrArg (· + 24#64) bInput)))
  have middleHigh : t.reg 15#5 = beWord s.mem (s.reg 11#5 + 16#64) := by
    have reg : t.reg 15#5 = d.reg 15#5 :=
      (decode_word_keeps e 17 15 0 (by decide +kernel)).trans (decode_word_keeps d 16 15 8 (by decide +kernel))
    exact reg.trans (hd.word.trans (congrArg₂ beWord cMem (congrArg (· + 16#64) cInput)))
  have upper : t.reg 16#5 = beWord s.mem (s.reg 11#5 + 8#64) :=
    (decode_word_keeps e 17 16 0 (by decide +kernel)).trans
      (he.word.trans (congrArg₂ beWord dMem (congrArg (· + 8#64) dInput)))
  have high : t.reg 17#5 = beWord s.mem (s.reg 11#5) := by
    have addr : e.reg 11#5 + BitVec.ofNat 64 0 = s.reg 11#5 := by
      simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using eInput
    exact ht.word.trans (congrArg₂ beWord eMem addr)
  rw [inputLoads, execute_append, execute_append, execute_append, execute_append, execute_append]
  change ReadResult s t
  refine ⟨?_, ht.memory.trans eMem, ?_,
    keep 2 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel),
    keep 9 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)⟩
  · change (⟨t.reg 12#5,t.reg 13#5,t.reg 14#5,t.reg 15#5,t.reg 16#5,t.reg 17#5⟩ : Words) = _
    rw [low, lower, middleLow, middleHigh, upper, high]
    simp only [beWord, ← Crypto.Kzg.FrFromDigest.reverse_load_word]
    rfl
  · rw [show t.pc = e.pc + 74#64 from ht.pc, show e.pc = d.pc + 74#64 from he.pc,
        show d.pc = c.pc + 74#64 from hd.pc, show c.pc = b.pc + 74#64 from hc.pc,
        show b.pc = a.pc + 74#64 from hb.pc, show a.pc = s.pc + 74#64 from ha.pc]
    simp only [BitVec.add_assoc]
    rfl

end Crypto.BlsFpFromBytes.RISCV64
