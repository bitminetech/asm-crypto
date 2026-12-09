import Proofs.BlsG1Double.RISCVStandardStart
import Proofs.BlsG1Double.RISCVStandardEmission

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Double.Standard.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (Op execute execute_append callerLeave reloadSlot reloadedFrame
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands observations data_grants_append run_core)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def reloadWidth (slot : FrameSlot) : Nat := if (savedOffset 480 slot).toNat < 512 then 2 else 4
private def reload : List Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 480 slot)) (reloadWidth slot))
private def finish : List Op := [scalar (.addi 2 2 592#64) 4, scalar .ret 2]

private def clearStatus : Op := scalar (.addi 10 0 0#64) 2
private def releaseCore : List Op := reload ++ finish
private theorem split_release : release = [clearStatus] ++ releaseCore := rfl
private theorem clear_effect (s : CPU) :
    let t := execute [clearStatus] s
    t.mem = s.mem ∧ t.reg 2 = s.reg 2 ∧ t.reg 10 = 0#64 := by
  simp (config := {decide := true}) [clearStatus, execute, scalar, Crypto.Poly1305.RISCV64.scalar,
    Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Crypto.RISCV64.Instruction.step, Crypto.RISCV64.reg_zero, Crypto.RISCV64.reg_put,
    Crypto.RISCV64.reg_advance]
  exact Crypto.RISCV64.reg_zero s


private def reloadStep (wide : Bool) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance (if wide then reloadWidth slot else 2)).put slot.register
    (s.mem.read64 (frameSlotAddress 480 s slot))

private theorem reload_steps (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 480 slot))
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
    execute [scalar (.addi 2 2 592#64) wide, scalar .ret 2] s =
      { (s.advance wide).put 2 (s.reg 2+592#64) with pc := s.reg 1 &&& ~~~1#64 } := by
  simp (config := {decide := true}) [execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put, Vector.getElem_set]

private theorem release_matches (s : CPU) :
    let actual := execute releaseCore s
    let old := execute (callerLeave 480) s
    actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := by
  have loaded : execute reload s = frameSlots.foldl (reloadStep true) s := reload_steps true _ _
  rw [show releaseCore = reload ++ finish from rfl,execute_append,loaded]
  have oldLoad : frameSlots.foldl (reloadStep false) s = reloadedFrame 480 s := rfl
  have together := reload_rel frameSlots s s rfl rfl
  rw [oldLoad] at together
  obtain ⟨eqRegs,eqMem⟩ := together
  rw [Crypto.Poly1305.RISCV64.caller_leave_execution]
  let a := frameSlots.foldl (reloadStep true) s
  let b := reloadedFrame 480 s
  have regs (r : Reg) : a.reg r = b.reg r := by unfold CPU.reg; rw [show a.regs = b.regs from eqRegs]
  rw [show finish = [scalar (.addi 2 2 592#64) 4, scalar .ret 2] from rfl,finish_effect]
  change ((a.advance 4).put 2 (a.reg 2+592#64)).regs = ((b.advance 2).put 2 (b.reg 2+592#64)).regs ∧
    a.mem = b.mem ∧ a.reg 1 &&& ~~~1#64 = b.reg 1 &&& ~~~1#64
  exact ⟨by unfold CPU.put CPU.advance; simp [regs 2#5,show a.regs = b.regs from eqRegs],eqMem,by rw [regs 1]⟩

def finished (s : CPU) := execute release (emitted s)

attribute [local irreducible] execute

structure ReturnFacts (initial out : CPU) : Prop where
  pc : out.pc = initial.reg 1#5
  sp : out.reg 2#5 = initial.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = initial.reg (frameSlot i.val).register

private theorem core_return_facts {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (execute releaseCore s) ∧ (execute releaseCore s).mem = s.mem := by
  have start : s.reg 2#5+480#64 = (savedArea c.cpu).base := by
    rw [sp,saved_base]
    change c.cpu.reg 2-592#64+480#64 = c.cpu.reg 2-112#64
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
  let actual := execute releaseCore s
  let old := execute (callerLeave 480) s
  have comparison : actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := release_matches s
  obtain ⟨regs,mem,pc⟩ := comparison
  have reg (r : Reg) : actual.reg r = old.reg r := by
    unfold CPU.reg
    rw [regs]
  change ReturnFacts c.cpu actual ∧ actual.mem = s.mem
  refine ⟨⟨?_,?_,?_⟩,mem.trans (caller_return_memory _ _)⟩
  · rw [pc,show old = execute (callerLeave 480) s from rfl,caller_return_pc]
    change s.mem.read64 (s.reg 2#5+480#64) &&& ~~~1#64 = c.cpu.reg 1#5
    rw [start]
    have link := read ⟨0,by decide⟩
    change s.mem.read64 ((savedArea c.cpu).base+0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned
  · rw [reg, show old = execute (callerLeave 480) s from rfl,caller_return_stack,sp]
    change c.cpu.reg 2-592#64+592#64 = c.cpu.reg 2#5
    rw [BitVec.sub_add_cancel]
    rfl
  · intro i
    have inFrame : frameSlot i.val ∈ frameSlots :=
      (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    rw [reg,show old = execute (callerLeave 480) s from rfl,caller_return_slot _ _ _ inFrame, frameSlotAddress,savedOffset,frameSlot_index,
      BitVec.ofNat_add,← BitVec.add_assoc]
    rw [start]
    exact read i

theorem return_facts {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (execute release s) ∧ (execute release s).mem = s.mem ∧ (execute release s).reg 10 = 0#64 := by
  let clear := execute [clearStatus] s
  obtain ⟨mem, stack, zero⟩ := clear_effect s
  have core := core_return_facts c (stack.trans sp) (by intro p h; rw [mem]; exact saved p h)
  have keeps : (execute releaseCore clear).reg 10 = clear.reg 10 := by
    have h : (Crypto.AES128CTR.RISCV64.runDecoded (aesOps releaseCore) clear).reg 10 = clear.reg 10 := by
      apply Crypto.AES128CTR.RISCV64.run_keeps_register
      decide +kernel
    simpa [aesOps, run_core] using h
  rw [split_release, execute_append]
  exact ⟨core.1, core.2.trans mem, keeps.trans zero⟩

theorem return_grants {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    DataGrants (aesOps release) s := by
  have grant : DataGrants (aesOps reload) s := by
    have fixed : FixedOperands [2#5] (aesOps reload) := .of_check (by decide +kernel)
    apply DataGrants.of_fixed_operands _ _ _ fixed
    intro op member a found
    have inList := List.mem_filterMap.mpr ⟨op,member,found⟩
    have forms : (aesOps reload).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
        (List.range 13).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (480 + 8 * i), .double⟩) := by decide +kernel
    rw [forms] at inList
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp inList
    have hi := List.mem_range.mp within
    apply incoming
    change (Access.read (s.reg 2#5+BitVec.ofNat 64 (480 + 8 * i)) .double).permitted c.cpu.mem = true
    rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+80#64 from congrArg Region.base (work_slice c.cpu),
      BitVec.add_assoc,← show BitVec.ofNat 64 80 = 80#64 from rfl,← BitVec.ofNat_add]
    exact c.readStack (80+(480 + 8 * i)) (by omega) (by change 80 + (480 + 8 * i) + 8 ≤ 672; omega)
  rw [split_release,aesOps,List.map_append]
  apply (data_grants_append _ _ _).mpr
  constructor
  · exact DataGrants.no_memory _ _ rfl
  · have cleared := clear_effect s
    have core : DataGrants (aesOps releaseCore) (execute [clearStatus] s) := by
      have mem := cleared.1
      have stack := cleared.2.1
      have grantCleared : DataGrants (aesOps reload) (execute [clearStatus] s) := by
        have fixed : FixedOperands [2#5] (aesOps reload) := .of_check (by decide +kernel)
        apply DataGrants.of_fixed_operands _ _ _ fixed
        intro op member a found
        have inList := List.mem_filterMap.mpr ⟨op,member,found⟩
        have forms : (aesOps reload).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
            (List.range 13).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (480 + 8 * i), .double⟩) := by decide +kernel
        rw [forms] at inList
        obtain ⟨i,within,rfl⟩ := List.mem_map.mp inList
        have hi := List.mem_range.mp within
        change (Access.read ((execute [clearStatus] s).reg 2 + BitVec.ofNat 64 (480 + 8 * i)) .double).permitted (execute [clearStatus] s).mem = true
        rw [mem, stack]
        apply incoming
        change (Access.read (s.reg 2#5 + BitVec.ofNat 64 (480 + 8 * i)) .double).permitted c.cpu.mem = true
        rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+80#64 from congrArg Region.base (work_slice c.cpu),
          BitVec.add_assoc,← show BitVec.ofNat 64 80 = 80#64 from rfl,← BitVec.ofNat_add]
        exact c.readStack (80+(480 + 8 * i)) (by omega) (by change 80 + (480 + 8 * i) + 8 ≤ 672; omega)
      rw [show releaseCore = reload ++ finish from rfl, aesOps, List.map_append]
      exact (data_grants_append _ _ _).mpr ⟨grantCleared,⟨rfl,rfl,trivial⟩⟩
    change DataGrants (aesOps releaseCore) (Crypto.AES128CTR.RISCV64.runDecoded (aesOps [clearStatus]) s)
    rw [show Crypto.AES128CTR.RISCV64.runDecoded (aesOps [clearStatus]) s = execute [clearStatus] s from run_core _ _]
    exact core

end Crypto.BlsG1Double.Standard.RISCV64
