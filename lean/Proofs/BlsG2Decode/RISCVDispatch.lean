import Proofs.BlsG2Decode.RISCVPending
import Proofs.BlsG2Decode.PointFrame

set_option maxRecDepth 22000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort (Machine ScalarBoard StateAgrees ScheduledCode)
open Crypto.Baseline (BorrowScope Region)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations runDecoded)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsG2Uncompress.RISCV64 (callerBytes)
open Crypto.BlsG2Double (readPoint)
open Crypto.BlsG1InSubgroup.RISCV64 (boolWord)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsG2Decode.Image (riscvInstructions)

theorem Pending.code {base : Addr} {initial s : CPU} (before : Pending base initial s)
    (h : Resources base initial) (env : MemorySchedule (scopeAt base initial).protected) :
    ScheduledCode env riscvInstructions base s :=
  h.wrapperAt env (fun p hit => before.outside p (.inl (.inl hit))
    (fun w => h.separated p (.inl w) (.inl hit)))

theorem point_slot_valid {s : CPU} (h : CallerMemory s) :
    (pointSlot s).Valid :=
  slice_valid (fullStack s) 3488 288 (full_stack_valid h) (by change 3776 ≤ 3904; decide) (by decide)

theorem point_slot_inside {s : CPU} (h : CallerMemory s) {p : Addr} (hit : (pointSlot s).Contains p) :
    (fullStack s).Contains p :=
  slice_inside (fullStack s) 3488 288 (full_stack_valid h) (by change 3776 ≤ 3904; decide) (by decide) p hit

theorem Pending.after_parser_guard {base : Addr} {initial s t : CPU}
    (pending : Pending base initial s) (h : CallerMemory initial) (pc : s.pc = base + 38#64)
    (agree : BorrowAgreement (scopeAt base initial).protected (runDecoded [parserGuard] s) t) :
    t.pc = base + (if s.reg 10#5 = 0#64 then 40#64 else 112#64) ∧ Pending base initial t ∧
      readPoint t.mem (pointSlot initial).base = readPoint s.mem (pointSlot initial).base := by
  have rout := parser_branch pc
  have reg (r : Crypto.RISCV64.Reg) : t.reg r = s.reg r := by
    rw [native_agree_reg agree r]
    simp only [Crypto.RISCV64.CPU.reg, rout.2.1]
  have keep (p : Addr) (held : (scopeAt base initial).protected p) : t.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (congrArg (·.cells p) rout.2.2)
  exact ⟨agree.pc.symm.trans rout.1,
    pending.advance h (reg _) (reg _) (reg _) (reg _) (fun p held _ => keep p held),
    point_frame (point_slot_valid h) (fun p hit => keep p (.inr (.inl (point_slot_inside h hit))))⟩

theorem retire_parser_dispatch {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (exit : ParserExit base initial s)
    (h : Resources base initial) (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations [parserGuard] s) n t ∧
      t.pc = base + (if s.reg 10#5 = 0#64 then 40#64 else 112#64) ∧ Pending base initial t ∧
      (∀ point, BlsG2Uncompress.reference (callerBytes initial) = some point →
        readPoint t.mem (pointSlot initial).base = point) := by
  obtain ⟨n,t,path,agree⟩ := retire_no_data fragments.2.2.1 exit.pc (by decide +kernel)
    (routes_public rfl) h (exit.pending.code h env) board state
  obtain ⟨pc,pending,point⟩ := exit.pending.after_parser_guard h.memory exit.pc agree
  exact ⟨n,t,path,pc,pending,fun p hp => point.trans (exit.scratch p hp)⟩

theorem retire_subgroup_dispatch {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (pc : s.pc = base + 40#64) (before : Pending base initial s)
    (h : Resources base initial) (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations subgroupLaunch s) n t ∧
      SubgroupEntered base initial s t ∧ Pending base initial t ∧
      readPoint t.mem (pointSlot initial).base = readPoint s.mem (pointSlot initial).base := by
  obtain ⟨n,t,path,agree⟩ := retire_no_data launch_fragments.2 pc (by decide +kernel)
    (subgroup_launch_public rfl rfl) h (before.code h env) board state
  obtain ⟨expected,mem⟩ := subgroup_launch pc before.stack
  have keep (p : Addr) (held : (scopeAt base initial).protected p) : t.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (congrArg (·.cells p) mem)
  have entered : SubgroupEntered base initial s t :=
    ⟨agree.pc.symm.trans expected.pc, (native_agree_reg agree _).trans expected.link,
      (native_agree_reg agree _).trans expected.stack, (native_agree_reg agree _).trans expected.point,
      (native_agree_reg agree _).trans expected.flag, (native_agree_reg agree _).trans expected.output⟩
  have gp := (native_agree_reg agree 3#5).trans
    (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  have tp := (native_agree_reg agree 4#5).trans
    (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  exact ⟨n,t,path,entered,before.advance h.memory entered.stack entered.output gp tp (fun p q _ => keep p q),
    point_frame (point_slot_valid h.memory) (fun p hit => keep p (.inr (.inl (point_slot_inside h.memory hit))))⟩

theorem flag_read {initial s : CPU} {m : Crypto.RISCV64.Memory} (h : CallerMemory initial)
    (sp : s.reg 2#5 = initial.reg 2#5 - 416#64)
    (read : ∀ p, (fullStack initial).Contains p → m.canRead p 1 = true) :
    (Access.read (s.reg 2#5 + 288#64) .double).permitted m = true := by
  have address : s.reg 2#5 + 288#64 = (fullStack initial).base + BitVec.ofNat 64 3776 := by
    rw [sp]
    unfold fullStack
    dsimp only
    bv_omega
  rw [address]
  exact BlsG2Uncompress.RISCV64.read_region _ _ (full_stack_valid h) read .double 3776
    (by change 3784 ≤ 3904; decide) (full_stack_aligned h) (by decide)

theorem flag_data (s : CPU)
    (read : (Access.read (s.reg 2#5 + 288#64) .double).permitted s.mem = true) :
    DataGrants [subgroupFlag, subgroupGuard] s := by
  refine ⟨?_, rfl, True.intro⟩
  change (((Access.read (s.reg 2#5 + 288#64) .double).permitted s.mem) && true) = true
  simp only [read, Bool.and_self]

theorem retire_flag_dispatch {base : Addr} {initial s : CPU} {env : MemorySchedule (scopeAt base initial).protected}
    {tick : Nat} {machine : Machine} (pc : s.pc = base + 48#64) (before : Pending base initial s)
    (h : Resources base initial) (read : ∀ p, (fullStack initial).Contains p → s.mem.canRead p 1 = true)
    (board : ScalarBoard machine) (state : StateAgrees machine s) :
    ∃ n t, Path (scopeAt base initial) env tick machine s (observations [subgroupFlag, subgroupGuard] s) n t ∧
      t.pc = base + (if s.mem.read64 (s.reg 2#5 + 288#64) = 0#64 then 112#64 else 54#64) ∧
      Pending base initial t ∧ readPoint t.mem (pointSlot initial).base = readPoint s.mem (pointSlot initial).base := by
  have align : base.toNat % 2 = 0 := by have := h.aligned; omega
  obtain ⟨n,t,run,view,system,agree,owned⟩ :=
    retire_ambient_fragment fragments.2.2.2.2.2.1 pc align (before.code h env)
      (flag_data _ (flag_read h.memory before.stack read))
      (flag_data _ (flag_read (s := s) h.memory before.stack (stack_read_view (base := base) read)))
      (subgroup_routes_public rfl rfl) h.ram board state
  have route := subgroup_branch pc
  have gp := (native_agree_reg agree 3#5).trans
    (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  have tp := (native_agree_reg agree 4#5).trans
    (Crypto.AES128CTR.RISCV64.run_keeps_register _ _ _ (by decide +kernel))
  have keep (p : Addr) (held : (scopeAt base initial).protected p) : t.mem.cells p = s.mem.cells p :=
    (agree.memory p held).symm.trans (congrArg (·.cells p) route.2.2.2)
  exact ⟨n,t,⟨run,view,system,owned⟩,agree.pc.symm.trans route.1,
    before.advance h.memory ((native_agree_reg agree _).trans route.2.1)
      ((native_agree_reg agree _).trans route.2.2.1) gp tp (fun p q _ => keep p q),
    point_frame (point_slot_valid h.memory) (fun p hit => keep p (.inr (.inl (point_slot_inside h.memory hit))))⟩

#print axioms Pending.code
#print axioms point_slot_valid
#print axioms point_slot_inside
#print axioms Pending.after_parser_guard
#print axioms retire_parser_dispatch
#print axioms retire_subgroup_dispatch
#print axioms flag_read
#print axioms flag_data
#print axioms retire_flag_dispatch

end Crypto.BlsG2Decode.RISCV64
