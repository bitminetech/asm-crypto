import Proofs.KzgBitReversal.X86ScanBit
import Proofs.Poly1305.X86Fragments
import Proofs.X86_64.PlatformFrame

namespace Crypto.KzgBitReversal.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (MemoryEffect ReadsAgree ObservedByte platformState)

inductive LocalForm (i : Instr) : Prop
  | ordinary (form : Crypto.Poly1305.X86_64.LocalForm i)
  | scanBit (same : i = bsr)

def localAccesses (s : Cpu) (i : Instr) : Option (List DataAccess) :=
  if i = bsr then some [] else Crypto.Poly1305.X86_64.localAccesses s i

theorem localAccesses_overlay (s : Cpu) (m : Mem) (i : Instr) :
    localAccesses {s with mem := m} i = localAccesses s i := by
  unfold localAccesses
  split <;> rfl

private theorem no_scan (i : Instr) (ordinary : Crypto.Poly1305.X86_64.LocalForm i) : i ≠ bsr := by
  intro identical
  subst i
  cases ordinary with
  | scalar h =>
    obtain ⟨shape, eq⟩ := h
    cases shape <;> cases eq
  | conditional _ _ _ h => cases h
  | multiply _ _ h => cases h
  | multiplyMemory _ _ _ h => cases h
  | multiplyLow _ _ _ _ h => cases h

theorem local_memory_effect (i : Instr) (s : Cpu) (m : Mem) (data : List DataAccess)
    (form : LocalForm i) (live : s.ms = none) (observed : localAccesses s i = some data)
    (reads : ReadsAgree data s.mem m) :
    ∃ effect : MemoryEffect, (∀ p, effect.touches p → ObservedByte data true p) ∧
      (step i s).mem = effect.apply s.mem ∧
      step i {s with mem := m} = {step i s with mem := effect.apply m} := by
  cases form with
  | ordinary known =>
    exact Crypto.Poly1305.X86_64.local_memory_effect i s m data known live
      (by simpa only [localAccesses, if_neg (no_scan i known)] using observed) reads
  | scanBit eq =>
    subst i
    refine ⟨.none, fun _ h => h.elim, ?_, ?_⟩ <;>
      simp (config := {decide := true}) [bsr, step, bitcntEncodable, Cpu.stopped, live, Cpu.readOperand,
        Cpu.getReg, bitScanStep, Cpu.undefBit, Cpu.setFlags, Cpu.setReg, Cpu.setRip, MemoryEffect.apply]
    all_goals split <;> rfl

def checkedForm (i : Instr) : Bool :=
  Crypto.Poly1305.X86_64.operationChecked i.op || decide (i = bsr)

theorem local_form (i : Instr) (member : i ∈ program) : LocalForm i := by
  have checked : program.all checkedForm = true := by decide +kernel
  have good := List.all_eq_true.mp checked i member
  simp only [checkedForm, Bool.or_eq_true, decide_eq_true_eq] at good
  exact good.elim (fun h => .ordinary (Crypto.Poly1305.X86_64.operation_checked h)) .scanBit

end Crypto.KzgBitReversal.X86_64
