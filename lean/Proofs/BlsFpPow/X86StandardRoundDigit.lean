import Proofs.BlsFpPow.X86StandardRoundCopy
import Proofs.BlsFpPow.X86StandardScanDigit
import Proofs.BlsFpPow.X86Scan

namespace Crypto.BlsFpPow.X86_64.Standard
open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted execute_append localAccesses)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.BlsFpPow.X86_64 (DigitSite examine examine_effect tableAddress)

def roundBranch : Instr := ⟨.jcc .e 116#64, 2⟩
def roundExamine : List Instr := examine ++ [roundBranch]
def roundExamined (s : Cpu) : Cpu := step roundBranch (execute examine s)

theorem round_examine_checked (accelerated : Bool) :
    checkedFragment accelerated 498 roundExamine = true := by
  cases accelerated <;> decide +kernel

theorem round_examine_grants {a : Authority} {s : Cpu} (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (read : DataPermitted a ⟨false, tableAddress s i.val, 8⟩) : DataGrants a roundExamine s := by
  have old := DigitSite.grants DigitSite.round i live index read
  change DataGrants a (examine ++ [DigitSite.round.branch]) s at old
  change DataGrants a (examine ++ [roundBranch]) s
  simp only [examine, DataGrants] at old ⊢
  exact ⟨old.1, old.2.1, old.2.2.1, old.2.2.2.1, old.2.2.2.2.1, old.2.2.2.2.2.1,
    old.2.2.2.2.2.2.1, ⟨[], rfl, by simp⟩, trivial⟩

theorem round_examine_effect (s : Cpu) (e : Nat) (i : Fin 96) (live : s.ms = none)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (literal : s.mem.readSize .q (tableAddress s i.val) = exponentWord e (i.val / 16))
    (target : canonical (s.rip + 27#64 + 116#64) = true)
    (legacyTarget : canonical (s.rip + 27#64 + DigitSite.round.displacement) = true) :
    (roundExamined s).rip = s.rip + 27#64 + (if digit e i.val = 0 then 116#64 else 0#64) ∧
    (roundExamined s).mem = s.mem ∧ (roundExamined s).ms = none ∧
    (roundExamined s).regs.get .rax = BitVec.ofNat 64 (digit e i.val) ∧
    (∀ r, GPR.rcx ≠ r → GPR.rax ≠ r → (roundExamined s).regs.get r = s.regs.get r) := by
  let ready := execute examine s
  obtain ⟨d, flag, pos, mem, readyLive⟩ := examine_effect s e i live index literal
  have zero : (BitVec.ofNat 64 (digit e i.val) == 0#64) = (digit e i.val == 0) := by
    have fits : digit e i.val < 2 ^ 64 := (digit_bound e i.val).trans (by decide)
    by_cases h : digit e i.val = 0
    · simp [h]
    · have neq : BitVec.ofNat 64 (digit e i.val) ≠ 0#64 := by
        intro eq
        apply h
        have n := congrArg BitVec.toNat eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits] at n
        exact n
      simp [h, neq]
  have kept (r : GPR) (cr : GPR.rcx ≠ r) (ar : GPR.rax ≠ r) :
      ready.regs.get r = s.regs.get r := by
    have old := DigitSite.keeps DigitSite.round s r cr ar e i live index literal legacyTarget
    unfold DigitSite.result DigitSite.branch at old
    rw [step_jcc _ _ readyLive (by intro _; simpa [pos, BitVec.add_assoc] using legacyTarget)] at old
    split at old <;> exact old
  unfold roundExamined roundBranch
  rw [step_jcc _ _ readyLive (by intro _; simpa [pos, BitVec.add_assoc] using target), flag, zero]
  by_cases h : digit e i.val = 0 <;>
    simp [h, pos, mem, readyLive, d, kept, BitVec.add_assoc]
  all_goals exact kept


theorem round_examine_exact {accelerated : Bool} {base : Val} (c : Invocation accelerated base) {s : Cpu}
    (current : Accumulator c s power) (i : Fin 96)
    (index : s.regs.get .r12 = BitVec.ofNat 64 i.val) (pc : s.rip = base + 498#64)
    (code : loaded (instructions accelerated) base s) :
    WrapperReplay accelerated base c.authority s (publicEvents roundExamine s) (roundExamined s) ∧
      Accumulator c (roundExamined s) power ∧
      (roundExamined s).rip = base + (if digit c.exponentWords.value i.val = 0 then 641#64 else 525#64) ∧
      (roundExamined s).regs.get .rax = BitVec.ofNat 64 (digit c.exponentWords.value i.val) ∧
      (roundExamined s).regs.get .r12 = s.regs.get .r12 := by
  obtain ⟨literal, grant⟩ := exponent_available c current.frame i
  have target : canonical (s.rip + 27#64 + 116#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact (c.wrapperRights.code 641 (by cases accelerated <;> decide +kernel)).1
  have legacyTarget : canonical (s.rip + 27#64 + DigitSite.round.displacement) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact (c.wrapperRights.code 547 (by cases accelerated <;> decide +kernel)).1
  obtain ⟨next, memory, live, digitReg, kept⟩ :=
    round_examine_effect s c.exponentWords.value i current.frame.active index literal target legacyTarget
  have frame : TableFrame c (roundExamined s) :=
    current.frame.move live memory (kept .rsp (by decide) (by decide))
      (kept .rbx (by decide) (by decide)) (kept .rbp (by decide) (by decide))
  have actual : execute roundExamine s = roundExamined s := by
    rw [roundExamine, execute_append]
    rfl
  have run := replay_fragment_events (round_examine_checked accelerated) pc code c.wrapperRights
    (round_examine_grants i current.frame.active index grant) (actual.symm ▸ live)
  refine ⟨actual ▸ run, current.move frame memory, ?_, digitReg, kept .r12 (by decide) (by decide)⟩
  rw [next, pc]
  by_cases h : digit c.exponentWords.value i.val = 0 <;> simp [h, BitVec.add_assoc]

end Crypto.BlsFpPow.X86_64.Standard
