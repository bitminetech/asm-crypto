import Proofs.BlsG2Double.RISCVStart
import Proofs.BlsG2Double.RISCVEmission

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Double.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg reg_put reg_advance reg_zero memory_advance memory_put)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute execute_append callerLeave reloadSlot reloadedFrame
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands observations data_grants_append run_core)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def reload : List Op :=
  [scalar (.addi 10 0 0#64) 2, scalar (.load .double 18 2 496) 2, scalar (.load .double 9 2 488) 2,
   scalar (.load .double 1 2 480) 2]

private def finish : List Op := [scalar (.addi 2 2 512#64) 4, scalar .ret 2]

private theorem split_release : release = reload ++ finish := rfl

private theorem clear_effect (s : CPU) :
    (scalar (.addi 10 0 0#64) 2).step s = (s.advance 2).put 10 0 := by
  change (s.advance 2).put 10 (s.reg 0 + 0#64) = _
  rw [reg_zero]
  rfl

private theorem load_effect (s : CPU) (r : Reg) (off : Addr) :
    (scalar (.load .double r 2 off) 2).step s =
      (s.advance 2).put r (s.mem.read64 (s.reg 2#5 + off)) := rfl

private theorem stack_release (s : CPU) :
    (scalar (.addi 2 2 512#64) 4).step s = (s.advance 4).put 2 (s.reg 2 + 512#64) := rfl

private theorem return_link (s : CPU) :
    (scalar .ret 2).step s = {s with pc := s.reg 1 &&& ~~~1#64} := rfl

private theorem release_effect (s : CPU) :
    let restored := (((s.put 10 0).put 18 (s.mem.read64 (s.reg 2#5+496#64))).put
      9 (s.mem.read64 (s.reg 2#5+488#64))).put 1 (s.mem.read64 (s.reg 2#5+480#64))
    execute release s = {restored.put 2 (s.reg 2#5+512#64) with
      pc := s.mem.read64 (s.reg 2#5+480#64) &&& ~~~1#64} := by
  simp (config := {decide := true}) only [release, execute, List.foldl_cons, List.foldl_nil,
    clear_effect, load_effect, stack_release, return_link, reg_put, reg_advance, memory_advance, memory_put,
    if_true, if_false]
  rfl

def finished (s : CPU) := execute release (emitted s)

attribute [local irreducible] execute

structure ReturnFacts (initial out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  sp : out.reg 2#5 = initial.reg 2#5
  status : out.reg 10 = 0
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register

theorem return_facts {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p)
    (retained : ∀ i : Fin 13, unspilled i → s.reg (savedReg i) = c.cpu.reg (savedReg i)) :
    ReturnFacts c.cpu (execute release s) ∧ (execute release s).mem = s.mem := by
  have start : s.reg 2#5+480#64 = (savedArea c.cpu).base := by
    rw [sp,saved_base]
    change c.cpu.reg 2-512#64+480#64 = c.cpu.reg 2-32#64
    bv_omega
  have read (i : Fin 3) : s.mem.read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (compactSaved i.val) := by
    have equal : s.mem.read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) =
        (savedMemory c.cpu).read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro (j : Fin 8)
      apply saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change 8 * i.val + j.val < 32
        have := i.isLt
        have := j.isLt
        omega)
    rw [equal,savedMemory]
    exact writeWords_word _ _ _ 3 _ i.isLt (by decide)
  have link : s.mem.read64 (s.reg 2#5 + 480#64) = c.cpu.reg 1 := by
    rw [start]
    have zero := read 0
    change s.mem.read64 ((savedArea c.cpu).base+0#64) = c.cpu.reg 1 at zero
    rwa [BitVec.add_zero] at zero
  have first : s.mem.read64 (s.reg 2#5 + 488#64) = c.cpu.reg 9 := by
    have h := read 1
    rwa [← start, BitVec.add_assoc] at h
  have second : s.mem.read64 (s.reg 2#5 + 496#64) = c.cpu.reg 18 := by
    have h := read 2
    rwa [← start, BitVec.add_assoc] at h
  rw [release_effect,link,first,second]
  refine ⟨⟨Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned,?_,?_,?_⟩,rfl⟩
  · change (((((s.put 10 0).put 18 (c.cpu.reg 18)).put 9 (c.cpu.reg 9)).put 1 (c.cpu.reg 1)).put 2
      (s.reg 2#5 + 512#64)).reg 2#5 = c.cpu.reg 2#5
    simp (config := {decide := true}) only [reg_put, if_false, if_true, sp, layout, BitVec.sub_add_cancel] <;> rfl
  · change (((((s.put 10 0).put 18 (c.cpu.reg 18)).put 9 (c.cpu.reg 9)).put 1 (c.cpu.reg 1)).put 2
      (s.reg 2#5 + 512#64)).reg 10#5 = 0#64
    simp (config := {decide := true}) only [reg_put, if_false, if_true]
  · intro i
    change (((((s.put 10 0).put 18 (c.cpu.reg 18)).put 9 (c.cpu.reg 9)).put 1 (c.cpu.reg 1)).put 2
      (s.reg 2#5 + 512#64)).reg (savedReg i) = c.cpu.reg (savedReg i)
    by_cases h : unspilled i
    · have outside : ∀ j : Fin 13, unspilled j →
          savedReg j ≠ 2 ∧ savedReg j ≠ 1 ∧ savedReg j ≠ 9 ∧ savedReg j ≠ 18 ∧ savedReg j ≠ 10 := by decide +kernel
      obtain ⟨spNe,linkNe,firstNe,secondNe,statusNe⟩ := outside i h
      simp only [Crypto.RISCV64.reg_put, if_neg spNe, if_neg linkNe, if_neg firstNe, if_neg secondNe, if_neg statusNe]
      split
      · rename_i zero
        rw [zero, Crypto.RISCV64.reg_zero]
      · exact retained i h
    · have casesSaved : ∀ j : Fin 13, ¬unspilled j → savedReg j = 1 ∨ savedReg j = 9 ∨ savedReg j = 18 := by
        decide +kernel
      rcases casesSaved i h with r | r | r <;>
        simp (config := {decide := true}) [r,Crypto.RISCV64.reg_put]

theorem return_grants {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    DataGrants (aesOps release) s := by
  have grant : DataGrants (aesOps reload) s := by
    have fixed : FixedOperands [2#5] (aesOps reload) := .of_check (by decide +kernel)
    apply DataGrants.of_fixed_operands _ _ _ fixed
    intro op member a found
    have inList := List.mem_filterMap.mpr ⟨op,member,found⟩
    have forms : (aesOps reload).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
        ([2, 1, 0] : List Nat).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (480 + 8 * i), .double⟩) := by decide +kernel
    rw [forms] at inList
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp inList
    have hi : i < 3 := by simp at within; omega
    apply incoming
    change (Access.read (s.reg 2#5+BitVec.ofNat 64 (480 + 8 * i)) .double).permitted c.cpu.mem = true
    rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+384#64 from congrArg Region.base (work_slice c.cpu),
      BitVec.add_assoc,← show BitVec.ofNat 64 384 = 384#64 from rfl,← BitVec.ofNat_add]
    exact c.readStack (384+(480 + 8 * i)) (by omega) (by change 384 + (480 + 8 * i) + 8 ≤ 896; omega)
  rw [split_release,aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨grant,⟨rfl,rfl,trivial⟩⟩

end Crypto.BlsG2Double.RISCV64
