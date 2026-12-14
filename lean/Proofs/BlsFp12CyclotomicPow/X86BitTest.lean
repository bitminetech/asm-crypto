import Proofs.BlsFp12CyclotomicPow.X86Args
import Proofs.BlsFp12CyclotomicPow.X86EntryReplay

set_option autoImplicit false
set_option maxRecDepth 17000

namespace Crypto.BlsFp12CyclotomicPow.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)

def bitTest := testArgs ++ [shiftExponent, lowBit, skipMultiply]

theorem shiftKeeps (s : Cpu) (live : s.ms = none) :
    ∀ r : GPR, r ≠ .rax → (step shiftExponent s).regs.get r = s.regs.get r := by
  intro r neq
  by_cases zero : Flags.shiftCount .q ((Value.trunc .b (s.regs.get .rcx)).setWidth 8) = 0
  · simp [shiftExponent, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.getReg,
      Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, neq, Ne.symm neq]
  · simp [shiftExponent, step, Cpu.stopped, live, Op.lockIllegal, zero, Cpu.readOperand, Cpu.getReg,
      Cpu.setReg, Cpu.setRip, Cpu.undefBit, Cpu.setFlags, Cpu.writeOperand, Regs.get_set_ne, neq, Ne.symm neq]

theorem dataTestKeeps (s : Cpu) (live : s.ms = none) : (step lowBit s).regs = s.regs := by
  simp [lowBit, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Operand.locked,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]

structure TestResult (initial s out : Cpu) (i : Fin 64) : Prop where
  pc : out.rip = initial.rip + (if (exponent initial).getLsbD i.val then 0x26b#64 else 0x27d#64)
  memory : out.mem = s.mem
  live : out.ms = none
  sp : out.regs.get .rsp = s.regs.get .rsp
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)

theorem test_run {base : Val} (c : Invocation base) (s : Cpu) (i : Fin 64)
    (placed : Placed c.cpu s c.authority)
    (pc : s.rip = c.cpu.rip + 0x25e#64) (live : s.ms = none)
    (counter : s.regs.get .r13 = BitVec.ofNat 64 i.val) (exp : s.regs.get .r12 = exponent c.cpu) :
    Path c.cpu c.authority s (observations testArgs s ++
      [(c.cpu.rip + 0x264#64, shiftExponent, []), (c.cpu.rip + 0x267#64, lowBit, []),
       (c.cpu.rip + 0x269#64, skipMultiply, [])]) (execute bitTest s) ∧
      TestResult c.cpu s (execute bitTest s) i := by
  let mid := execute testArgs s
  let shifted := step shiftExponent mid
  let tested := step lowBit shifted
  have argEff := test_args s i live counter
  have midLive : mid.ms = none := by unfold mid; rw [argEff]; exact live
  have midMemory : mid.mem = s.mem := by unfold mid; rw [argEff]
  have midPC : mid.rip = c.cpu.rip + 0x264#64 := by
    unfold mid
    rw [argEff]
    change s.rip + 6#64 = _
    rw [pc, BitVec.add_assoc]
    rfl
  have midIndex : mid.regs.get .rcx = BitVec.ofNat 64 i.val := by unfold mid; rw [argEff]; simp
  have midWord : mid.regs.get .rax = exponent c.cpu := by
    unfold mid
    rw [argEff]
    simpa (config := {decide := true}) [Regs.get_set_ne] using exp
  have prep := scalar_observations scalarFragments.2.2.2.1 pc (test_grants c.authority s) midLive placed
  have shRun := step_at (LinkedReplay.placed prep placed) midLive midPC (by decide) (by decide +kernel)
    linked_sites.2.2.2.2.2.1 (.shift rfl) (show observed mid shiftExponent = some [] from rfl) (by simp)
  obtain ⟨_, shiftPC, shiftLive, _⟩ := Crypto.X25519.Invert.X86_64.shift_data mid midLive
  have atTest : shifted.rip = c.cpu.rip + 0x267#64 := by
    change (step shiftExponent mid).rip = _
    rw [show (step shiftExponent mid).rip = mid.rip + 3#64 from shiftPC, midPC, BitVec.add_assoc]
    rfl
  have seenTest := step_at (LinkedReplay.placed shRun (LinkedReplay.placed prep placed)) shiftLive atTest
    (by decide) (by decide +kernel) linked_sites.2.2.2.2.2.2.1 (.test rfl)
    (show observed shifted lowBit = some [] from rfl) (by simp)
  obtain ⟨_, testedPC, testedLive, _⟩ := Crypto.X25519.Invert.X86_64.test_data shifted shiftLive
  have atBranch : tested.rip = c.cpu.rip + 0x269#64 := by
    change (step lowBit shifted).rip = _
    rw [show (step lowBit shifted).rip = shifted.rip + 2#64 from testedPC, atTest, BitVec.add_assoc]
    rfl
  have seenBranch := step_at (LinkedReplay.placed seenTest (LinkedReplay.placed shRun (LinkedReplay.placed prep placed)))
    testedLive atBranch (by decide) (by decide +kernel) linked_sites.2.2.2.2.2.2.2.1 (.branch .e 18#64 2 rfl)
    (show observed tested skipMultiply = some [] from rfl) (by simp)
  have target : canonical (mid.rip + 25#64) = true := by
    rw [midPC, BitVec.add_assoc]
    exact wrapper_canonical placed 0x27d (by decide +kernel)
  obtain ⟨donePC, doneLive, doneMem⟩ := exponent_branch mid i (exponent c.cpu) midLive midIndex midWord target
  have shape : execute bitTest s = step skipMultiply tested := by
    rw [bitTest, Crypto.Poly1305.X86_64.execute_append]
    rfl
  have regs : (step skipMultiply tested).regs = tested.regs := by
    have jump : tested.rip + 2#64 + 18#64 = c.cpu.rip + 0x27d#64 := by
      rw [atBranch, BitVec.add_assoc, BitVec.add_assoc]
      rfl
    unfold skipMultiply
    have liveTested : tested.ms = none := testedLive
    have destination : canonical (tested.rip + BitVec.ofNat 64 2 + 18#64) = true := by
      change canonical (tested.rip + 2#64 + 18#64) = true
      rw [jump]
      exact wrapper_canonical placed 0x27d (by decide +kernel)
    rw [step_jcc (s := tested) .e 18#64 liveTested (fun _ => destination)]
  rw [shape]
  refine ⟨by simpa only [show (execute testArgs s).rip = _ from midPC, show (step shiftExponent mid).rip = _ from atTest, show (step lowBit shifted).rip = _ from atBranch, mid, shifted, List.append_assoc, List.append_nil, List.cons_append] using Path.wrapper (((prep.append shRun).append seenTest).append seenBranch) (.nil _),
    ⟨?_, doneMem.trans midMemory, doneLive, ?_, ?_⟩⟩
  · change (step skipMultiply tested).rip = _ at donePC
    rw [donePC, midPC]
    cases (exponent c.cpu).getLsbD i.val <;> simp [BitVec.add_assoc]
  · rw [regs, show tested.regs = shifted.regs from dataTestKeeps shifted shiftLive,
      show shifted.regs.get .rsp = mid.regs.get .rsp from shiftKeeps mid midLive _ (by decide)]
    unfold mid
    rw [argEff]
    simp (config := {decide := true}) [Regs.get_set_ne]
  · intro j
    have distinct : savedReg j ≠ .rax := by fin_cases j <;> decide
    rw [regs, show tested.regs = shifted.regs from dataTestKeeps shifted shiftLive,
      show shifted.regs.get (savedReg j) = mid.regs.get (savedReg j) from shiftKeeps mid midLive _ distinct]
    unfold mid
    rw [argEff]
    fin_cases j <;> simp (config := {decide := true}) [savedReg, Regs.get_set_ne]

end Crypto.BlsFp12CyclotomicPow.X86_64
