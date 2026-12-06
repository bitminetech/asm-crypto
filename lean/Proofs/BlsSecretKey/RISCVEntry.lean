import Proofs.BlsSecretKey.RISCVDecision
import Proofs.BlsSecretKey.RISCVReturn

namespace Crypto.BlsSecretKey.RISCV64

open Crypto.RISCV64 (Addr CPU Reg)
open Crypto.Poly1305.RISCV64 (Op execute execute_append)
open Crypto.P256.ModAdd (subLimbs)
open Crypto.P256.ModAdd.RISCV64 (flagWord)
open Crypto.Kzg.FrFromBytes.RISCV64 (modulusWordsAt)
open Crypto.Kzg.FrFromDigest (digestAt digestWords)
open Crypto.Kzg.FrSub (modulusWords)
open EthLib.Cryptography.Bls (Fr)

def validKey (s : CPU) : Prop :=
  let n := keyValue (digestAt s.mem (s.reg 10#5))
  n ≠ 0 ∧ n < Fr.modulus

instance (s : CPU) : Decidable (validKey s) :=
  inferInstanceAs (Decidable (_ ≠ 0 ∧ _ < Fr.modulus))

def prefixCode : List Op := loadKey ++ combine ++ locate ++ compare ++ test

def modulusAddress (s : CPU) : Addr := s.pc + BitVec.ofInt 64 modulusOffset

def validModulus (s : CPU) : Prop :=
  modulusWordsAt (s.put 29#5 (modulusAddress s)) = modulusWords

theorem keeps {ops : List Op} (s : CPU) (r : Reg)
    (safe : ops.all (fun i => !(i.target == some r)) = true) : (execute ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons i more ih =>
    simp only [List.all_cons, Bool.and_eq_true, Bool.not_eq_true', beq_eq_false_iff_ne] at safe
    exact (ih (i.step s) safe.2).trans (i.keeps_register s r safe.1)

structure Decision (s out : CPU) : Prop where
  position : out.pc = s.pc + if validKey s then 410#64 else 422#64
  memory : out.mem = s.mem
  input : inputValues out = digestWords s.mem (s.reg 10#5)
  result : out.reg 11#5 = s.reg 11#5
  stack : out.reg 2#5 = s.reg 2#5
  link : out.reg 1#5 = s.reg 1#5

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6800000 in
theorem decision (s : CPU) (linked : validModulus s) : Decision s (execute prefixCode s) := by
  let a := execute loadKey s
  let b := execute combine a
  let c := execute locate b
  let d := execute compare c
  let t := execute test d
  have load := input_effect s
  have combined := combine_effect a
  have located := locate_effect b
  have compared := compare_effect c located.borrow
  have memB : b.mem = s.mem := combined.memory.trans load.memory
  have memC : c.mem = s.mem := located.memory.trans memB
  have addrC : c.reg 29#5 = modulusAddress s := by
    rw [located.address, combined.pc, load.pc, modulusAddress]
    simp only [BitVec.add_assoc]
    rfl
  have constants : modulusWordsAt c = modulusWords := by
    have derived : modulusWordsAt c = modulusWordsAt (s.put 29#5 (modulusAddress s)) := by
      simp [modulusWordsAt, addrC, memC]
    exact derived.trans linked
  have preserved_b (r : Reg) (safe : combine.all (fun op => !(op.target == some r)) = true) :
      b.reg r = a.reg r := keeps a r safe
  have preserved_c (r : Reg) (safe : locate.all (fun op => !(op.target == some r)) = true) :
      c.reg r = b.reg r := keeps b r safe
  have values : inputValues c = digestWords s.mem (s.reg 10#5) := by
    have e12 := (preserved_c 12#5 (by decide +kernel)).trans (preserved_b 12#5 (by decide +kernel))
    have e13 := (preserved_c 13#5 (by decide +kernel)).trans (preserved_b 13#5 (by decide +kernel))
    have e14 := (preserved_c 14#5 (by decide +kernel)).trans (preserved_b 14#5 (by decide +kernel))
    have e15 := (preserved_c 15#5 (by decide +kernel)).trans (preserved_b 15#5 (by decide +kernel))
    have same : inputValues c = inputValues a := by simp only [inputValues, e12, e13, e14, e15]
    exact same.trans load.words
  let borrow := (subLimbs (digestWords s.mem (s.reg 10#5)) modulusWords).2
  let nonzero := decide (anyWord (digestWords s.mem (s.reg 10#5)) ≠ 0#64)
  have borrowFlag : d.reg 5#5 = flagWord borrow := by
    have carry : d.reg 5#5 = flagWord (subLimbs (inputValues c) (modulusWordsAt c)).2 := compared.borrow
    rw [carry, values, constants]
  have nzFlag : d.reg 30#5 = flagWord nonzero := by
    have throughLocate : c.reg 30#5 = b.reg 30#5 := preserved_c 30 (by decide +kernel)
    have words : inputValues a = digestWords s.mem (s.reg 10#5) := load.words
    have flag : b.reg 30#5 = flagWord (decide (anyWord (inputValues a) ≠ 0#64)) := combined.indicator
    exact compared.indicator.trans (throughLocate.trans (by rw [flag, words]))
  have check := test_effect d borrow nonzero borrowFlag nzFlag
  have correct : (borrow && nonzero) = true ↔ validKey s := by
    rw [Bool.and_eq_true, decide_eq_true_eq, and_comm]
    exact check_key s.mem (s.reg 10#5)
  have keepsAll (r : Reg) (allowed : prefixCode.all (fun op => !(op.target == some r)) = true) :
      t.reg r = s.reg r := by
    have sequence : execute prefixCode s = t := by simp only [prefixCode, execute_append, a, b, c, d, t]
    exact sequence ▸ keeps s r allowed
  simp only [prefixCode, execute_append]
  change Decision s t
  refine ⟨?_, check.2.2.trans (compared.memory.trans memC), ?_,
    keepsAll 11 (by decide +kernel), keepsAll 2 (by decide +kernel), keepsAll 1 (by decide +kernel)⟩
  · rw [check.1, compared.pc, located.pc, combined.pc, load.pc]
    by_cases accepted : validKey s
    · rw [if_pos (correct.mpr accepted), if_pos accepted]
      simp only [BitVec.add_assoc]
      rfl
    · rw [if_neg (fun yes => accepted (correct.mp yes)), if_neg accepted]
      simp only [BitVec.add_assoc]
      rfl
  · have keepsTail (r : Reg) (safeCompare : compare.all (fun op => !(op.target == some r)) = true)
        (safeTest : test.all (fun op => !(op.target == some r)) = true) :
        t.reg r = c.reg r := (keeps d r safeTest).trans (keeps c r safeCompare)
    have e12 := keepsTail 12#5 (by decide +kernel) (by decide +kernel)
    have e13 := keepsTail 13#5 (by decide +kernel) (by decide +kernel)
    have e14 := keepsTail 14#5 (by decide +kernel) (by decide +kernel)
    have e15 := keepsTail 15#5 (by decide +kernel) (by decide +kernel)
    have same : inputValues t = inputValues c := by simp only [inputValues, e12, e13, e14, e15]
    exact same.trans values

end Crypto.BlsSecretKey.RISCV64
