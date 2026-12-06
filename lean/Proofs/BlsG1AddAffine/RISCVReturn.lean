import Proofs.BlsG1AddAffine.RISCVStart
import Proofs.BlsG1Double.RISCVReturn

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddAffine.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Baseline (Region)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)
open Crypto.Poly1305.RISCV64 (Op execute execute_append callerLeave reloadSlot reloadedFrame
  caller_return_slot caller_return_stack caller_return_pc caller_return_memory scalar savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlot frameSlots frameSlot_index)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands observations data_grants_append run_core)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private def reloadWidth (_ : FrameSlot) : Nat := 4
private def reload : List Op :=
  frameSlots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 624 slot)) (reloadWidth slot))
private def finish : List Op := [scalar (.addi 2 2 736#64) 4, scalar .ret 2]

def rawRelease : List Op := reload ++ finish

private theorem split_release : rawRelease = reload ++ finish := rfl

private def reloadStep (wide : Bool) (s : CPU) (slot : FrameSlot) : CPU :=
  (s.advance (if wide then reloadWidth slot else 2)).put slot.register
    (s.mem.read64 (frameSlotAddress 624 s slot))

private theorem reload_steps (wide : Bool) (slots : List FrameSlot) (s : CPU) :
    execute (slots.map (fun slot => scalar (.load .double slot.register 2 (savedOffset 624 slot))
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
    execute [scalar (.addi 2 2 736#64) wide, scalar .ret 2] s =
      { (s.advance wide).put 2 (s.reg 2+736#64) with pc := s.reg 1 &&& ~~~1#64 } := by
  simp (config := {decide := true}) [execute, scalar, Crypto.Poly1305.RISCV64.scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, CPU.advance, CPU.reg, CPU.put, Vector.getElem_set]

private theorem release_matches (s : CPU) :
    let actual := execute rawRelease s
    let old := execute (callerLeave 624) s
    actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := by
  have loaded : execute reload s = frameSlots.foldl (reloadStep true) s := reload_steps true _ _
  rw [split_release,execute_append,loaded]
  have oldLoad : frameSlots.foldl (reloadStep false) s = reloadedFrame 624 s := rfl
  have together := reload_rel frameSlots s s rfl rfl
  rw [oldLoad] at together
  obtain ⟨eqRegs,eqMem⟩ := together
  rw [Crypto.Poly1305.RISCV64.caller_leave_execution]
  let a := frameSlots.foldl (reloadStep true) s
  let b := reloadedFrame 624 s
  have regs (r : Reg) : a.reg r = b.reg r := by unfold CPU.reg; rw [show a.regs = b.regs from eqRegs]
  rw [show finish = [scalar (.addi 2 2 736#64) 4, scalar .ret 2] from rfl,finish_effect]
  change ((a.advance 4).put 2 (a.reg 2+736#64)).regs = ((b.advance 2).put 2 (b.reg 2+736#64)).regs ∧
    a.mem = b.mem ∧ a.reg 1 &&& ~~~1#64 = b.reg 1 &&& ~~~1#64
  exact ⟨by unfold CPU.put CPU.advance; simp [regs 2#5,show a.regs = b.regs from eqRegs],eqMem,by rw [regs 1]⟩

private theorem execute_cons (h : Op) (t : List Op) (s : CPU) :
    execute (h :: t) s = execute t (h.step s) := rfl

attribute [local irreducible] execute

open Crypto.BlsG1Double.RISCV64 (ReturnFacts)

theorem return_facts {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (execute rawRelease s) ∧ (execute rawRelease s).mem = s.mem := by
  have start : s.reg 2#5+624#64 = (savedArea c.cpu).base := by
    rw [sp,saved_base]
    change c.cpu.reg 2-736#64+624#64 = c.cpu.reg 2-112#64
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
  let actual := execute rawRelease s
  let old := execute (callerLeave 624) s
  have comparison : actual.regs = old.regs ∧ actual.mem = old.mem ∧ actual.pc = old.pc := release_matches s
  obtain ⟨regs,mem,pc⟩ := comparison
  have reg (r : Reg) : actual.reg r = old.reg r := by
    unfold CPU.reg
    rw [regs]
  change ReturnFacts c.cpu actual ∧ actual.mem = s.mem
  refine ⟨⟨?_,?_,?_⟩,mem.trans (caller_return_memory _ _)⟩
  · rw [pc,show old = execute (callerLeave 624) s from rfl,caller_return_pc]
    change s.mem.read64 (s.reg 2#5+624#64) &&& ~~~1#64 = c.cpu.reg 1#5
    rw [start]
    have link := read ⟨0,by decide⟩
    change s.mem.read64 ((savedArea c.cpu).base+0#64) = c.cpu.reg 1#5 at link
    rw [BitVec.add_zero] at link
    rw [link]
    exact Crypto.HMACSHA256.RISCV64.aligned_link _ c.returnAligned
  · rw [reg, show old = execute (callerLeave 624) s from rfl,caller_return_stack,sp]
    change c.cpu.reg 2-736#64+736#64 = c.cpu.reg 2#5
    rw [BitVec.sub_add_cancel]
    rfl
  · intro i
    have inFrame : frameSlot i.val ∈ frameSlots :=
      (show ∀ j : Fin 13, frameSlot j.val ∈ frameSlots by decide +kernel) i
    rw [reg,show old = execute (callerLeave 624) s from rfl,caller_return_slot _ _ _ inFrame, frameSlotAddress,savedOffset,frameSlot_index,
      BitVec.ofNat_add,← BitVec.add_assoc]
    rw [start]
    exact read i

theorem return_grants {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    DataGrants (aesOps rawRelease) s := by
  have grant : DataGrants (aesOps reload) s := by
    have fixed : FixedOperands [2#5] (aesOps reload) := .of_check (by decide +kernel)
    apply DataGrants.of_fixed_operands _ _ _ fixed
    intro op member a found
    have inList := List.mem_filterMap.mpr ⟨op,member,found⟩
    have forms : (aesOps reload).filterMap Crypto.AES128CTR.RISCV64.Op.memoryOperand =
        (List.range 13).map (fun i => ⟨false, 2#5, BitVec.ofNat 64 (624 + 8 * i), .double⟩) := by decide +kernel
    rw [forms] at inList
    obtain ⟨i,within,rfl⟩ := List.mem_map.mp inList
    have hi := List.mem_range.mp within
    apply incoming
    change (Access.read (s.reg 2#5+BitVec.ofNat 64 (624 + 8 * i)) .double).permitted c.cpu.mem = true
    rw [sp,show (layout c.cpu).work = (stackRegion c.cpu).base+672#64 from congrArg Region.base (work_slice c.cpu),
      BitVec.add_assoc,← show BitVec.ofNat 64 672 = 672#64 from rfl,← BitVec.ofNat_add]
    exact c.readStack (672+(624 + 8 * i)) (by omega) (by change 672 + (624 + 8 * i) + 8 ≤ 1408; omega)
  rw [split_release,aesOps,List.map_append]
  exact (data_grants_append _ _ _).mpr ⟨grant,⟨rfl,rfl,trivial⟩⟩

def statusCode : Op := scalar (.addi 10 0 0#64) 2

def statusReady (s : CPU) := (s.advance 2).put 10#5 0#64

private theorem status_ready (s : CPU) : statusCode.step s = statusReady s := by
  have reg0 : s.reg 0#5 = 0#64 := Crypto.RISCV64.reg_zero s
  simp [statusCode,statusReady,scalar,Crypto.Poly1305.RISCV64.scalar,Op.step,
    Crypto.ChaCha20.RISCV64.Op.step,Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,reg0]

def returned (s : CPU) := execute rawRelease (statusReady s)

theorem release_abi {base : Addr} (c : Invocation base) {s : CPU} (sp : s.reg 2#5 = (layout c.cpu).work)
    (saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (savedMemory c.cpu).cells p) :
    ReturnFacts c.cpu (returned s) ∧ (returned s).mem = s.mem := by
  have stack : (statusReady s).reg 2#5 = (layout c.cpu).work := by
    simp [statusReady,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,sp]
  exact return_facts c stack saved

private theorem reload_preserves_result (slots : List FrameSlot) (s : CPU)
    (known : ∀ x ∈ slots, x.register ≠ 10#5) :
    (slots.foldl (reloadStep true) s).reg 10#5 = s.reg 10#5 := by
  induction slots generalizing s with
  | nil => rfl
  | cons item rest ih =>
    rw [List.foldl_cons,ih _ (fun x h => known x (List.mem_cons_of_mem _ h))]
    have other : (10#5 : Reg) ≠ item.register := (known item (by simp)).symm
    simp [reloadStep,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,other]

theorem release_status (s : CPU) : (returned s).reg 10#5 = 0#64 := by
  have load (t : CPU) : execute reload t = frameSlots.foldl (reloadStep true) t := reload_steps true _ _
  have step := finish_effect (execute reload (statusReady s)) 4
  unfold returned
  rw [split_release,execute_append,show finish = [scalar (.addi 2 2 736#64) 4,scalar .ret 2] from rfl,step]
  have preserved (t : CPU) : ({(t.advance 4).put 2 (t.reg 2+736#64) with
      pc := t.reg 1 &&& ~~~1#64} : CPU).reg 10#5 = t.reg 10#5 := by
    change ((t.advance 4).put 2 (t.reg 2+736#64)).reg 10#5 = _
    simp [Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance]
  rw [preserved,load,reload_preserves_result _ _ (by decide +kernel)]
  simp [statusReady,Crypto.RISCV64.reg_put]

theorem release_path {base : Addr} (c : Invocation base) {s : CPU}
    (placed : Placed c.cpu s) (pc : s.pc = c.cpu.pc+624#64)
    (sp : s.reg 2#5 = (layout c.cpu).work)
    (incoming : ∀ a : Access, a.permitted c.cpu.mem = true → a.permitted s.mem = true) :
    Path c.cpu s (observations (aesOps release) s) (returned s) := by
  have stack : (statusReady s).reg 2#5 = (layout c.cpu).work := by
    simp [statusReady,Crypto.RISCV64.reg_put,Crypto.RISCV64.reg_advance,sp]
  have data : DataGrants (aesOps release) s := by
    change ((Crypto.AES128CTR.RISCV64.Op.core statusCode).accesses s).tail.all (Access.permitted s.mem) = true ∧
      DataGrants (aesOps rawRelease) (statusCode.step s)
    rw [status_ready]
    exact ⟨rfl,return_grants c stack incoming⟩
  have linked := fragment_path placed (show s.pc = c.cpu.pc+BitVec.ofNat 64 624 from pc) (show checkFragment riscvInstructions 624 (aesOps release) = true from by decide +kernel) data
  have code : release = statusCode :: rawRelease := rfl
  have model : execute release s = returned s := by
    rw [code]
    have entered := execute_cons statusCode rawRelease s
    rw [entered,status_ready]
    rfl
  rw [model] at linked
  exact linked

end Crypto.BlsG1AddAffine.RISCV64
