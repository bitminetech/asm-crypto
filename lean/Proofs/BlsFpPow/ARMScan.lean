import Proofs.BlsFpPow.ARMDigitPath

namespace Crypto.BlsFpPow.ARM64

open Arm64
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Kzg.FrInverse.ARM64 (decrement)

theorem DigitSite.registers (site : DigitSite) (s : State) (register : Reg) :
    (execute site.test s).readReg64 register = s.readReg64 register := by
  cases site <;> simp only [DigitSite.test, testDigit, scanTest, execute, execInstWithSvc] <;>
    split <;> rfl

theorem scan_latch_registers (s : State) (register : Reg) (kept : register ≠ .x21) :
    (runDecoded scanLatch s).readReg64 register = s.readReg64 register := by
  simp only [scanLatch, decrement, runDecoded, execInstWithSvc]
  split <;> cases register
  all_goals try rfl
  all_goals
    rename_i index
    have indexNe : index ≠ 21#5 := fun h => kept (by rw [h])
    simp [execAddSubImm, evalAddSub, State.advancePC, State.setPC, State.setPState,
      State.readReg64, State.readReg, State.writeReg64, State.writeReg, RegFile.read, RegFile.write, Reg.x21, indexNe]

def EncodedExponent (s : State) (e : Nat) : Prop :=
  ∀ k : Fin 6,
    s.mem.canRead (s.readReg64 .x20 + BitVec.ofNat 64 (8 * k.val)) 8 = true ∧
    s.mem.read64 (s.readReg64 .x20 + BitVec.ofNat 64 (8 * k.val)) = exponentWord e k.val

theorem EncodedExponent.keep {s t : State} {e : Nat} (encoded : EncodedExponent s e)
    (memory : t.mem = s.mem) (address : t.readReg64 .x20 = s.readReg64 .x20) : EncodedExponent t e := by
  intro k
  rw [memory, address]
  exact encoded k

theorem EncodedExponent.atDigit {s : State} {e : Nat} (encoded : EncodedExponent s e) (i : Fin 96) :
    s.mem.canRead (exponentAddress s i.val) 8 = true ∧
      s.mem.read64 (exponentAddress s i.val) = exponentWord e (i.val / 16) :=
  encoded ⟨i.val / 16, by have := i.isLt; omega⟩

structure ScanResult (base : Word) (s out : State) (e count : Nat) : Prop where
  pc : out.pc = base + (if rounds e count = 0 then 184#64 else 224#64)
  index : rounds e count ≠ 0 → out.readReg64 .x21 = BitVec.ofNat 64 (rounds e count - 1)
  digit : rounds e count ≠ 0 → out.readReg64 .x22 = BitVec.ofNat 64 (digit e (rounds e count - 1))
  memory : out.mem = s.mem
  stack : out.sp = s.sp
  destination : out.readReg64 .x19 = s.readReg64 .x19
  exponent : out.readReg64 .x20 = s.readReg64 .x20
  status : out.status = s.status


set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
theorem scan_leading (base : Word) (s : State) (e index : Nat) (bounds : index < 96)
    (pc : s.pc = base + 152#64) (running : s.status = .Running)
    (image : (imageAt base .wrapper).CodeLoaded s.mem)
    (counter : s.readReg64 .x21 = BitVec.ofNat 64 index) (encoded : EncodedExponent s e) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧ ScanResult base s out e (index + 1) := by
  induction index using Nat.strong_induction_on generalizing s with
  | h index earlier =>
    let digitIndex : Fin 96 := ⟨index, bounds⟩
    let checked := runDecoded inspect s
    let branch := execute (DigitSite.scan.test) checked
    have access := encoded.atDigit digitIndex
    obtain ⟨inspections, testPath, checkedResult, nextPC, checkedMemory, checkedStack, checkedStatus⟩ :=
      DigitSite.scan.path e digitIndex pc image running counter access.1 access.2
    change LinkedExecution (imageAt base) s inspections branch at testPath
    change Inspected s checked (digit e index) at checkedResult
    change branch.pc = _ at nextPC
    change branch.mem = s.mem at checkedMemory
    change branch.sp = s.sp at checkedStack
    change branch.status = s.status at checkedStatus
    have dest : branch.readReg64 .x19 = s.readReg64 .x19 :=
      (DigitSite.scan.registers checked .x19).trans checkedResult.result
    have exponentAddress : branch.readReg64 .x20 = s.readReg64 .x20 :=
      (DigitSite.scan.registers checked .x20).trans checkedResult.address
    have checkedIndex : branch.readReg64 .x21 = BitVec.ofNat 64 index :=
      (DigitSite.scan.registers checked .x21).trans (checkedResult.index.trans counter)
    by_cases zero : digit e index = 0
    · have atLatch : branch.pc = base + 176#64 := by
        simpa only [DigitSite.next, digitIndex, zero, if_true] using nextPC
      let next := runDecoded scanLatch branch
      have advanced := scan_progress branch digitIndex checkedIndex
      have nextLive : next.status = .Running := advanced.2.2.2.trans (checkedStatus.trans running)
      have admitted : Checked 176 scanLatch := by decide +kernel
      obtain ⟨latchEvents, _, latchPath⟩ := wrapper_fragment admitted atLatch (testPath.keeps_code image) nextLive
      have memory : next.mem = s.mem := advanced.2.2.1.trans checkedMemory
      have stack : next.sp = s.sp := (scan_latch_registers branch .sp (by decide)).trans checkedStack
      have keptDest : next.readReg64 .x19 = s.readReg64 .x19 :=
        (scan_latch_registers branch .x19 (by decide)).trans dest
      have keptExp : next.readReg64 .x20 = s.readReg64 .x20 :=
        (scan_latch_registers branch .x20 (by decide)).trans exponentAddress
      have status : next.status = s.status := advanced.2.2.2.trans checkedStatus
      have first := testPath.append latchPath
      by_cases done : index = 0
      · subst index
        refine ⟨next, _, first, ⟨?_, ?_, ?_, memory, stack, keptDest, keptExp, status⟩⟩
        · have jumped := advanced.1
          simp only [digitIndex, Fin.val_mk, Nat.lt_irrefl, if_false, atLatch, BitVec.add_assoc] at jumped
          simpa only [rounds, zero, if_true] using jumped
        · simp [rounds, zero]
        · simp [rounds, zero]
      · have positive : 0 < index := Nat.pos_of_ne_zero done
        have before : index - 1 < index := by omega
        have again : next.pc = base + 152#64 := by
          have jumped := advanced.1
          simp only [digitIndex, Fin.val_mk, positive, if_true, atLatch] at jumped
          change next.pc = _ at jumped
          bv_omega
        have decrementIndex : next.readReg64 .x21 = BitVec.ofNat 64 (index - 1) := by
          have step := advanced.2.1
          change next.readReg64 .x21 = _ at step
          rw [step, checkedIndex]
          calc
            BitVec.ofNat 64 index - 1#64 = BitVec.ofNat 64 (index - 1 + 1) - 1#64 := by
              rw [Nat.sub_add_cancel positive]
            _ = _ := by rw [BitVec.ofNat_add, BitVec.add_sub_cancel]
        obtain ⟨out, tail, path, found⟩ := earlier (index - 1) before next (before.trans bounds) again
          nextLive (first.keeps_code image) decrementIndex (encoded.keep memory keptExp)
        have roundsEq : rounds e (index + 1) = rounds e ((index - 1) + 1) := by
          rw [rounds, if_pos zero, Nat.sub_add_cancel positive]
        refine ⟨out, _, first.append path, ⟨?_, ?_, ?_, found.memory.trans memory, found.stack.trans stack,
          found.destination.trans keptDest, found.exponent.trans keptExp, found.status.trans status⟩⟩
        · rw [roundsEq]; exact found.pc
        · rw [roundsEq]; exact found.index
        · rw [roundsEq]; exact found.digit
    · have selected : branch.pc = base + 224#64 := by
        simpa only [DigitSite.next, digitIndex, zero, if_false] using nextPC
      have value : branch.readReg64 .x22 = BitVec.ofNat 64 (digit e index) :=
        (DigitSite.scan.registers checked .x22).trans checkedResult.value
      refine ⟨branch, inspections, testPath, ⟨?_, ?_, ?_, checkedMemory, checkedStack, dest, exponentAddress, checkedStatus⟩⟩
      · simpa [rounds, zero] using selected
      · intro _; simpa [rounds, zero] using checkedIndex
      · intro _; simpa [rounds, zero] using value

end Crypto.BlsFpPow.ARM64
