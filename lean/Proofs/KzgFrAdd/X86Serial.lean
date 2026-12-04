import Proofs.KzgFrAdd.X86Effects

namespace Crypto.Kzg.FrAdd.X86_64

open X86 Crypto.P256.ModAdd
open Crypto.P256.ModAdd.X86_64 (readLimbs writeLimbs read_unmodified)
open Crypto.Kzg.FrSub (modulus modulusWords)
open Crypto.Kzg.FrSub.X86_64 (limbsInRegisters stores clobbers stores_effect)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.X86_64 (byteView byteView_read64)

def body : List Instr := sumCode ++ saveSum ++ subtractModulus ++ selectResult ++ stores

attribute [local irreducible] sumCode saveSum subtractModulus selectResult stores

set_option maxRecDepth 10000 in
set_option maxHeartbeats 7000000 in
theorem serial_effect (s : Cpu) (live : s.ms = none)
    (poolValue : readLimbs s.mem (constantAddr s.rip) = modulusWords)
    (leftBound : (readLimbs s.mem (s.regs.get .rsi)).value < modulus)
    (rightBound : (readLimbs s.mem (s.regs.get .rdx)).value < modulus)
    (returnSeparate : ∀ i : Fin 8, 32 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - s.regs.get .rdi).toNat)
    (returns : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    let a := readLimbs s.mem (s.regs.get .rsi)
    let b := readLimbs s.mem (s.regs.get .rdx)
    let out := execute program s
    byteView out.mem = writeLimbs (byteView s.mem) (s.regs.get .rdi) (selectLimbs a b modulusWords) ∧
      out.ms = none ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧
      out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧
      ∀ r ∉ .rsp :: clobbers, out.regs.get r = s.regs.get r := by
  let a := readLimbs s.mem (s.regs.get .rsi)
  let b := readLimbs s.mem (s.regs.get .rdx)
  let summed := execute sumCode s
  let saved := execute saveSum summed
  let reduced := execute subtractModulus saved
  let selected := execute selectResult reduced
  let stored := execute stores selected
  obtain ⟨sum, summedPC, summedMem, summedLive, summedRegs⟩ := sum_effect s live
  obtain ⟨backup, sameSum, savedPC, savedMem, savedLive, savedRegs⟩ := saved_effect summed summedLive
  have beforeReduce : saved.rip = s.rip + 42#64 := by
    rw [savedPC, summedPC, BitVec.add_assoc]
    rfl
  obtain ⟨reducedValue, reducedBorrow, savedValue, reducedMem, reducedLive, reducedRegs⟩ :=
    subtraction_effect s.rip saved savedLive beforeReduce
  obtain ⟨selectedValue, selectedMem, selectedLive, selectedRegs⟩ := select_effect reduced reducedLive
  rw [savedValue, backup, sum, reducedValue, reducedBorrow, sameSum, sum, savedMem, summedMem, poolValue] at selectedValue
  have result : limbsInRegisters selected = selectLimbs a b modulusWords :=
    selectedValue.trans (borrow_select a b leftBound rightBound)
  have preserved (r : GPR) (kept : r ∉ clobbers) : selected.regs.get r = s.regs.get r :=
    (selectedRegs r kept).trans ((reducedRegs r kept).trans ((savedRegs r kept).trans (summedRegs r kept)))
  obtain ⟨memory, registers, storedLive⟩ := stores_effect selected selectedLive
  rw [result, preserved .rdi (by simp [clobbers]), selectedMem, reducedMem, savedMem, summedMem] at memory
  have stack : stored.regs.get .rsp = s.regs.get .rsp := by
    rw [registers]
    exact preserved .rsp (by simp [clobbers])
  have returnWord : stored.mem.readSize .q (stored.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [stack, byteView_read64, byteView_read64, memory, read_unmodified _ _ _ _ returnSeparate]
  change stored.ms = none at storedLive
  have ready : stored.stopped = false := by simp [Cpu.stopped, storedLive]
  have last := return_effect stored ready (returnWord ▸ returns)
  have finish : execute program s = step returnInstr stored := by
    simp only [program, execute, List.foldl_append, List.foldl_cons, List.foldl_nil, stored, selected, reduced, saved, summed]
  dsimp only
  rw [finish, last]
  refine ⟨memory, storedLive, returnWord, by simp [Regs.get_set_same, stack], ?_⟩
  intro r outside
  simp only [List.mem_cons, not_or] at outside
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm outside.1), registers]
  exact preserved r outside.2

end Crypto.Kzg.FrAdd.X86_64
