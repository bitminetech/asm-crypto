import Proofs.BlsG2Add.RISCVStart
import Proofs.BlsG2Add.RISCVSelectCode

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute scalar execute_append callerLeave reloadSlot reloadedFrame
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands observations data_grants_append run_core)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def reloadWidth (_ : FrameSlot) : Nat := 4
private def reload : List Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 1056 slot)) (reloadWidth slot))
private def finish : List Op := [scalar (.addi 2 2 1168#64) 4, scalar .ret 2]

private theorem scalar_addi_two (s : CPU) :
    (scalar (.addi 10 0 0) 2).step s = (s.advance 2).put 10 (s.reg 0#5 + 0#64) := rfl

private def clearStatus : Op := imm 10 0 0 2

private theorem split_release : release = [clearStatus] ++ (reload ++ finish) := rfl

private def reloadStep (wide : Bool) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance (if wide then reloadWidth slot else 2)).put slot.register
    (s.mem.read64 (frameSlotAddress 1056 s slot))

private theorem reload_steps (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 1056 slot))
      (if wide then reloadWidth slot else 2))) s = slots.foldl (reloadStep wide) s := by
  induction slots generalizing s with
  | nil => rfl
  | cons slot tail ih =>
    change execute _ (reloadStep wide s slot) = _
    exact ih _

private theorem reload_rel (slots : List FrameSlot) (s t : CPU) (regs : s.regs = t.regs) (mem : s.mem = t.mem) :
    let a := slots.foldl (reloadStep true) s
    let b := slots.foldl (reloadStep false) t
    a.regs = b.regs ∧ a.mem = b.mem := by
  induction slots generalizing s t with
  | nil => exact ⟨regs,mem⟩
  | cons slot tail ih =>
    apply ih
    · have sp : s.reg 2#5 = t.reg 2#5 := by unfold CPU.reg; rw [regs]
      unfold reloadStep CPU.put frameSlotAddress
      simp [CPU.advance,sp,regs,mem]
    · exact mem

private theorem finish_effect (s : CPU) (wide : Nat) :
    execute [scalar (.addi 2 2 1168#64) wide, scalar .ret 2] s =
      { (s.advance wide).put 2 (s.reg 2+1168#64) with pc := s.reg 1 &&& ~~~1#64 } := by
  let next := (s.advance wide).put 2 (s.reg 2 + 1168#64)
  change ({next with pc := next.reg 1 &&& ~~~1#64} : CPU) =
    {next with pc := s.reg 1 &&& ~~~1#64}
  have link : next.reg 1 = s.reg 1 := by
    simp (config := {decide := true}) only [next, Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance, if_false]
  rw [link]

private theorem release_matches (s : CPU) :
    let actual := execute (reload ++ finish) s
    let old := execute (callerLeave 1056) s
    actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := by
  have loaded : execute reload s = frameSlots.foldl (reloadStep true) s := reload_steps true _ _
  rw [execute_append,loaded]
  have oldLoad : frameSlots.foldl (reloadStep false) s = reloadedFrame 1056 s := rfl
  have together := reload_rel frameSlots s s rfl rfl
  rw [oldLoad] at together
  obtain ⟨eqRegs,eqMem⟩ := together
  rw [Crypto.Poly1305.RISCV64.caller_leave_execution]
  let a := frameSlots.foldl (reloadStep true) s
  let b := reloadedFrame 1056 s
  have regs (r : Reg) : a.reg r = b.reg r := by unfold CPU.reg; rw [show a.regs = b.regs from eqRegs]
  rw [show finish = [scalar (.addi 2 2 1168#64) 4, scalar .ret 2] from rfl,finish_effect]
  change ((a.advance 4).put 2 (a.reg 2+1168#64)).regs = ((b.advance 2).put 2 (b.reg 2+1168#64)).regs ∧
    a.mem = b.mem ∧ a.reg 1 &&& ~~~1#64 = b.reg 1 &&& ~~~1#64
  exact ⟨by unfold CPU.put CPU.advance; simp [regs 2#5,show a.regs = b.regs from eqRegs],eqMem,by rw [regs 1]⟩

def finished (s : CPU) := execute release s

private theorem execute_clear (s : CPU) : execute [clearStatus] s = clearStatus.step s := rfl

private theorem facts_keep_status (s : CPU) : (execute (reload ++ finish) s).reg 10#5 = s.reg 10#5 := by
  rw [← run_core (reload ++ finish) s]
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  have cert : (aesOps (reload ++ finish)).all (fun op => op.registerTarget != some 10#5) = true := by decide +kernel
  intro op h
  exact bne_iff_ne.mp (List.all_eq_true.mp cert op h)

attribute [local irreducible] execute

structure ReturnFacts (initial out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  sp : out.reg 2#5 = initial.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register

private theorem return_core {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (execute (reload ++ finish) s) ∧ (execute (reload ++ finish) s).mem = s.mem := by
  have start : s.reg 2#5+1056#64 = (savedArea c.cpu).base := by
    rw [sp,saved_base]
    change c.cpu.reg 2-1168#64+1056#64 = c.cpu.reg 2-112#64
    bv_omega
  have read (i : Fin 13) : s.mem.read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.reg (frameSlot i.val).register := by
    have equal : s.mem.read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) =
        (savedMemory c.cpu).read64 ((savedArea c.cpu).base+BitVec.ofNat 64 (8 * i.val)) := by
      apply read64_eq_of_cells
      intro (j : Fin 8)
      apply saved
      rw [BitVec.add_assoc,← BitVec.ofNat_add]
      exact caller_region_contains_offset _ (saved_valid c) _ (by
        change 8 * i.val + j.val < 112
        have := i.isLt
        have := j.isLt
        omega)
    rw [equal,savedMemory]
    exact writeWords_word _ _ _ 13 _ i.isLt (by decide)
  let actual := execute (reload ++ finish) s
  let old := execute (callerLeave 1056) s
  have comparison : actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := release_matches s
  obtain ⟨regs,mem,pc⟩ := comparison
  have reg (r : Reg) : actual.reg r = old.reg r := by
    unfold CPU.reg
    rw [regs]
  change ReturnFacts c.cpu actual ∧ actual.mem = s.mem
  refine ⟨⟨?_,?_,?_⟩,mem.trans (caller_return_memory _ _)⟩
  · rw [pc,show old = execute (callerLeave 1056) s from rfl,caller_return_pc]
    change s.mem.read64 (s.reg 2#5+1056#64) &&& ~~~1#64 = c.cpu.reg 1#5
    rw [start]
    have link := read ⟨0,by decide⟩
    change s.mem.read64 ((savedArea c.cpu).base+0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned
  · rw [reg, show old = execute (callerLeave 1056) s from rfl,caller_return_stack,sp]
    change c.cpu.reg 2-1168#64+1168#64 = c.cpu.reg 2#5
    rw [BitVec.sub_add_cancel]
    rfl
  · intro i
    have inFrame : frameSlot i.val ∈ frameSlots :=
      (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    rw [reg,show old = execute (callerLeave 1056) s from rfl,caller_return_slot _ _ _ inFrame, frameSlotAddress,savedOffset,frameSlot_index,
      BitVec.ofNat_add,← BitVec.add_assoc]
    rw [start]
    exact read i

theorem return_facts {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (finished s) ∧ (finished s).mem = s.mem ∧ (finished s).reg 10#5 = 0#64 := by
  let post := clearStatus.step s
  have staySP : post.reg 2#5 = s.reg 2#5 := by
    unfold post clearStatus imm
    rw [scalar_addi_two]
    simp [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance]
  have stayMem : post.mem = s.mem := rfl
  have zero : post.reg 10#5 = 0#64 := by
    unfold post clearStatus imm
    rw [scalar_addi_two]
    simp [Crypto.RISCV64.reg_put,show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  have align := staySP.trans sp
  have initialized (p : Addr) (hit : (savedArea c.cpu).Contains p) :
      post.mem.cells p = (savedMemory c.cpu).cells p := by rw [stayMem]; exact saved p hit
  obtain ⟨caller,unchanged⟩ := return_core c align initialized
  have exactCode : finished s = execute (reload ++ finish) post := by
    rw [finished,split_release,execute_append,execute_clear]
  rw [exactCode]
  exact ⟨caller,unchanged.trans stayMem,(facts_keep_status post).trans zero⟩

theorem return_grants {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    DataGrants (aesOps release) s := by
  let cleared := clearStatus.step s
  have grant : DataGrants (aesOps reload) cleared := by
    have fixed : FixedOperands [2#5] (aesOps reload) := .of_check (by decide +kernel)
    apply DataGrants.of_fixed_operands _ _ _ fixed
    intro op member a found
    have inList := List.mem_filterMap.mpr ⟨op,member,found⟩
    have forms : (aesOps reload).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
        (List.range 13).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (1056 + 8 * i), .double⟩) := by decide +kernel
    rw [forms] at inList
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp inList
    have hi := List.mem_range.mp within
    apply incoming
    change (Access.read (cleared.reg 2#5+BitVec.ofNat 64 (1056 + 8 * i)) .double).permitted c.cpu.mem = true
    have sameSP : cleared.reg 2#5 = s.reg 2#5 := by
      unfold cleared clearStatus imm
      rw [scalar_addi_two]
      simp [Crypto.RISCV64.reg_put, Crypto.RISCV64.reg_advance]
    rw [sameSP,sp,show (layout c.cpu).work = (stackRegion c.cpu).base+1456#64 from congrArg Region.base (work_slice c.cpu),
      BitVec.add_assoc,← show BitVec.ofNat 64 1456 = 1456#64 from rfl,← BitVec.ofNat_add]
    exact c.readStack (1456+(1056 + 8 * i)) (by omega) (by change 1456 + (1056 + 8 * i) + 8 ≤ 2624; omega)
  rw [split_release]
  change (((Crypto.AES128CTR.RISCV64.Op.core clearStatus).accesses s).drop 1).all (Access.permitted s.mem) = true ∧
    DataGrants (aesOps (reload ++ finish)) cleared
  refine ⟨rfl,?_⟩
  rw [aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨grant,⟨rfl,rfl,trivial⟩⟩

end Crypto.BlsG2Add.RISCV64
