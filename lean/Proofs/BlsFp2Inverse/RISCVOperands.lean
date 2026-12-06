import Proofs.BlsFp2Inverse.RISCVFrame

namespace Crypto.BlsFp2Inverse.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg reg_put reg_zero)
open Crypto.AES128CTR.RISCV64 (runDecoded)

structure Pointers (initial current : CPU) : Prop where
  work : current.reg 2#5 = (layout initial).temporary
  input : current.reg 18#5 = (layout initial).input
  output : current.reg 9#5 = (layout initial).output

theorem resolve_pointer {initial current : CPU} (p : Pointers initial current) (slot : Slot) :
    resolved current slot = (slot.area (layout initial)).base := by
  cases slot <;> simp only [resolved, Slot.area, Crypto.HMACSHA256.regionSlice,
    inputArea, outputArea, temporaryArea, p.work, p.input, p.output]

structure ChildRegisters (site : Site) (base : Addr) (initial before entry : CPU) : Prop where
  pc : entry.pc = target site base
  stack : entry.reg 2 = (layout initial).temporary
  input : entry.reg 18 = before.reg 18
  output : entry.reg 9 = before.reg 9
  link : entry.reg 1 = resume site base
  memory : entry.mem = before.mem
  dest : entry.reg (if site = .invertNorm then 11 else 10) = (site.destination.area (layout initial)).base
  sources : ((List.zip (if site = .invertNorm then [10] else [11,12]) site.sources).all
    fun (reg, slot) => entry.reg reg == (slot.area (layout initial)).base) = true

private theorem pc_put_equal (s : CPU) (a : Addr) (r : Reg) :
    ({s with pc := a} : CPU).reg r = s.reg r := rfl

private theorem call_keeper (s : CPU) (ret dest : Addr) (r : Reg) (distinct : r ≠ 1) :
    ({ s.put 1 ret with pc := dest } : CPU).reg r = s.reg r := by
  rw [pc_put_equal, reg_put, if_neg distinct]
  split
  · rename_i zero
    rw [zero, reg_zero]
  · rfl

theorem child_registers (site : Site) (base : Addr) {initial before : CPU}
    (ptrs : Pointers initial before) (pc : before.pc = base + BitVec.ofNat 64 (setupOffset site)) :
    ChildRegisters site base initial before (entered site before) := by
  have new := target_pc site base before pc
  let args := runDecoded (arguments site) before
  have prepared := arguments_effect site before
  have sameArgs := prepared.registers
  simp only [resolve_pointer ptrs] at sameArgs
  have bodyPC : args.pc = base + BitVec.ofNat 64 site.rvOffset := by
    rw [show args.pc = _ from prepared.pc, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases site <;> rfl
  have branch : entered site before = { args.put 1 (resume site base) with pc := target site base } :=
    call_effect site _ _ bodyPC
  refine ⟨new.1, ?_, ?_, ?_, new.2, ?_, ?_, ?_⟩
  · rw [branch, call_keeper _ _ _ _ (by decide)]
    exact prepared.stack.trans ptrs.work
  · rw [branch, call_keeper _ _ _ _ (by decide)]
    exact prepared.input
  · rw [branch, call_keeper _ _ _ _ (by decide)]
    exact prepared.output
  · rw [branch, show ({ args.put 1 (resume site base) with pc := target site base } : CPU).mem = args.mem by rfl]
    exact prepared.memory
  · rw [branch, call_keeper]
    · cases site <;> simp_all (config := {decide := true}) [Site.arguments, Site.destination, args]
    · cases site <;> decide
  · have unchanged (r : Reg) (away : r ≠ 1) : (entered site before).reg r = args.reg r := by
      rw [branch]
      exact call_keeper _ _ _ r away
    have a := unchanged 10#5 (by decide)
    have b := unchanged 11#5 (by decide)
    have d := unchanged 12#5 (by decide)
    cases site <;> simp_all (config := {decide := true}) [Site.arguments, Site.sources, args]

end Crypto.BlsFp2Inverse.RISCV64
