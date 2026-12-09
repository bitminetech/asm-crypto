import Proofs.BlsFpMul.X86ADXReplay
import Proofs.BlsFpMul.X86ADXNumeric
import Proofs.BlsFpMul.X86StandardReturn
import Proofs.AES128CTR.X86SboxRegisters

namespace Crypto.BlsFpMul.X86_64.ADX

open Crypto.BlsFpMul.X86_64
open Crypto.BlsFpMul.X86_64.StandardCall (entry clearStatus releaseSlot)

open X86
open Crypto.Kzg.FrMul.X86_64 (base_accesses)
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (AccessForm accessForms DataByte linear)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_live_before)

private def forms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .adx _ .q _ (.reg _ false) => some []
  | .mulx .q .rbp .rax (.mem src) => some [⟨false, src, 8⟩]
  | .muldiv .mul .q (.reg _ false) | .cmov _ .q _ (.reg _ false) => some []
  | .imulr .q _ (.mem src) none | .cmov _ .q _ (.mem src) => some [⟨false, src, 8⟩]
  | _ => accessForms i

private theorem accesses_from_forms (i : Instr) (s : Cpu) (form : LocalForm i) :
    dataAccesses s i = (forms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  cases form with
  | dual _ _ _ _ shape => subst i; rfl
  | wide _ _ _ shape => subst i; rfl
  | base known =>
    cases known with
    | product _ _ shape | factor _ _ _ _ shape => subst i; rfl
    | base known =>
      cases known with
      | select _ _ _ _ _ shape | selectRegister _ _ _ _ shape => subst i; rfl
      | scalar scalar =>
        have baseRead : dataAccesses s i = Crypto.Kzg.FrMul.X86_64.dataAccesses s i := by
          obtain ⟨op, len⟩ := i
          obtain ⟨shape, eq⟩ := scalar
          change op = shape.op at eq
          subst op
          cases shape <;> rfl
        rw [baseRead, base_accesses s i (.scalar scalar), Crypto.P256.ModAdd.X86_64.scalar_accesses scalar,
        Crypto.X86_64.dataAccesses_forms i s scalar]
        have same : forms i = accessForms i := by
          obtain ⟨op, len⟩ := i
          obtain ⟨shape, eq⟩ := scalar
          change op = shape.op at eq
          subst op
          cases shape <;> rfl
        rw [same]

private def keepsAddress (r : GPR) (i : Instr) : Bool :=
  match i.op with
  | .bin .add .q (.reg d false) src | .bin .adc .q (.reg d false) src
  | .bin .sub .q (.reg d false) src | .bin .sbb .q (.reg d false) src =>
    decide (d ≠ r) && !src.locked
  | .adx _ .q d (.reg _ false) => decide (d ≠ r)
  | .mulx .q .rbp .rax (.mem ea) => decide (r ≠ .rax ∧ r ≠ .rbp) && !ea.lock
  | .muldiv .mul .q (.reg _ false) => decide (r ≠ .rax ∧ r ≠ .rdx)
  | .imulr .q d (.mem ea) none => decide (d ≠ r) && !ea.lock
  | .cmov .ae .q d (.reg _ false) => decide (d ≠ r)
  | _ => Crypto.AES128CTR.X86_64.keepsRegister r i

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5500000 in
private theorem keeps_address (s : Cpu) (i : Instr) (r : GPR) (checked : keepsAddress r i = true)
    (live : s.ms = none) : (X86.step i s).regs.get r = s.regs.get r := by
  obtain ⟨op, len⟩ := i
  unfold keepsAddress at checked
  split at checked
  · rename_i d src shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, checked.2])]
    exact Regs.get_set_ne _ _ _ _ checked.1
  · rename_i d src shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [Crypto.Poly1305.X86_64.step_adc_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, checked.2])]
    exact Regs.get_set_ne _ _ _ _ checked.1
  · rename_i d src shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [Crypto.P256.ModAdd.X86_64.step_sub_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, checked.2])]
    exact Regs.get_set_ne _ _ _ _ checked.1
  · rename_i d src shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [step_sbb_reg_op _ _ _ _ live (by simpa using checked.2)]
    exact Regs.get_set_ne _ _ _ _ checked.1
  · rename_i chain d src shape
    change op = _ at shape
    subst op
    have other := of_decide_eq_true checked
    cases chain <;> simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked,
      Cpu.setReg, Cpu.setFlags, Cpu.setRip, Regs.get_set_ne, other]
  · rename_i ea shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [mulx_memory s ea len live checked.2]
    simp [Cpu.setReg, Cpu.setRip, Regs.get_set_ne, Ne.symm checked.1.1, Ne.symm checked.1.2]
  · rename_i src shape
    change op = _ at shape
    subst op
    obtain ⟨rax, rdx⟩ := of_decide_eq_true checked
    change (X86.step (Crypto.X86_64.mulOperand (.reg src) len) s).regs.get r = _
    rw [Crypto.X86_64.step_multiply _ _ _ live rfl]
    simp [Cpu.setMdPair, Cpu.setReg, Cpu.setFlags, Cpu.setRip, Cpu.undefBit, Regs.get_set_ne, Ne.symm rax, Ne.symm rdx]
  · rename_i d ea shape
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at checked
    change op = _ at shape
    subst op
    rw [step_imulr _ _ _ _ (show Live s from live) (by decide) (show (Operand.mem ea).locked = false from checked.2)]
    exact Regs.get_set_ne _ _ _ _ checked.1
  · rename_i d src shape
    change op = _ at shape
    subst op
    have other := of_decide_eq_true checked
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, other]
  · exact Crypto.AES128CTR.X86_64.keeps_register s r _ checked

structure AddressWindow where
  reg : GPR
  write : Bool
  size : Nat
  deriving DecidableEq

private def fitsWindow (w : AddressWindow) (f : AccessForm) : Bool :=
  decide (f.ea.base = some w.reg ∧ f.ea.ripRel = false ∧ f.write = w.write ∧
    f.ea.disp.toNat + f.bytes ≤ w.size)

private def poolOffset (next : Nat) (f : AccessForm) : Nat :=
  (BitVec.ofNat 64 next + f.ea.disp).toNat

private def fitsPool (next : Nat) (f : AccessForm) : Bool :=
  decide (f.ea.base = none ∧ f.ea.ripRel = true ∧ f.write = false ∧
    Standard.x86ADXModulusOffset ≤ poolOffset next f ∧ poolOffset next f + f.bytes ≤ Standard.x86ADXModulusOffset + 56)

private def fitsForm (ws : List AddressWindow) (next : Nat) (pool : Bool) (f : AccessForm) : Bool :=
  decide (f.ea.index = none ∧ f.ea.seg = none) && (ws.any (fun w => fitsWindow w f) || (pool && fitsPool next f))

private def bodyChecked (ws : List AddressWindow) (pool : Bool) : Nat → List Instr → Bool
  | _, [] => true
  | off, i :: tail =>
    instructionAllowed i.op && linear i && ws.all (fun w => keepsAddress w.reg i) &&
      (forms i).any (fun fs => fs.all (fitsForm ws (off + i.len) pool)) && bodyChecked ws pool (off + i.len) tail

def DataPermitted (access : Authority) (a : DataAccess) : Prop :=
  ∀ p, DataByte a p → canonical p = true ∧ (if a.write then access.writable p else access.readable p)

structure BodyRights (context : Authority) (base : Val) (ws : List AddressWindow) (pool : Bool) (s : Cpu) : Prop where
  window : ∀ w ∈ ws, ∀ off width, off + width ≤ w.size →
    DataPermitted context ⟨w.write, s.regs.get w.reg + BitVec.ofNat 64 off, width⟩
  constants : pool = true → ∀ off width, Standard.x86ADXModulusOffset ≤ off → off + width ≤ Standard.x86ADXModulusOffset + 56 →
    DataPermitted context ⟨false, base + BitVec.ofNat 64 off, width⟩

private theorem window_eval (s : Cpu) (nr : Val) (w : AddressWindow) (f : AccessForm)
    (direct : f.ea.index = none ∧ f.ea.seg = none) (fit : fitsWindow w f = true) :
    f.eval s nr = ⟨w.write, s.regs.get w.reg + BitVec.ofNat 64 f.ea.disp.toNat, f.bytes⟩ := by
  obtain ⟨reg, relative, write, _⟩ := of_decide_eq_true fit
  simp [AccessForm.eval, Ea.addr, Ea.offset, direct.1, direct.2, reg, relative, write]

private theorem pool_eval (s : Cpu) (base : Val) (next : Nat) (f : AccessForm)
    (direct : f.ea.index = none ∧ f.ea.seg = none) (fit : fitsPool next f = true) :
    f.eval s (base + BitVec.ofNat 64 next) =
      ⟨false, base + BitVec.ofNat 64 (poolOffset next f), f.bytes⟩ := by
  obtain ⟨reg, relative, write, _, _⟩ := of_decide_eq_true fit
  rw [poolOffset, BitVec.ofNat_toNat]
  simp [AccessForm.eval, Ea.addr, Ea.offset, direct.2, relative, write, BitVec.add_assoc]

private theorem checked_forms {ws : List AddressWindow} {pool : Bool} {base : Val} {next : Nat}
    {s : Cpu} {context : Authority} (rights : BodyRights context base ws pool s)
    (f : AccessForm) (checked : fitsForm ws next pool f = true) :
    DataPermitted context (f.eval s (base + BitVec.ofNat 64 next)) := by
  simp only [fitsForm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  rcases checked.2 with ⟨w, member, fit⟩ | ⟨poolOn, fit⟩
  · rw [window_eval s _ w f checked.1 fit]
    exact rights.window w member _ _ (of_decide_eq_true fit).2.2.2
  · rw [pool_eval s base next f checked.1 fit]
    obtain ⟨_, _, _, lower, upper⟩ := of_decide_eq_true fit
    exact rights.constants poolOn _ _ (by omega) upper

private theorem step_rights {ws : List AddressWindow} {pool : Bool} {base : Val} {s : Cpu} {context : Authority}
    {i : Instr} (rights : BodyRights context base ws pool s) (kept : ws.all (fun w => keepsAddress w.reg i) = true)
    (live : s.ms = none) : BodyRights context base ws pool (X86.step i s) := by
  refine ⟨?_, rights.constants⟩
  intro w member off width fits
  rw [keeps_address s i w.reg (List.all_eq_true.mp kept w member) live]
  exact rights.window w member off width fits

private theorem body_grants {ws : List AddressWindow} {pool : Bool} {base : Val} {off : Nat}
    {s : Cpu} {context : Authority} {ops : List Instr}
    (check : bodyChecked ws pool off ops = true) (rights : BodyRights context base ws pool s)
    (pc : s.rip = base + BitVec.ofNat 64 off) (live : (execute ops s).ms = none) : DataGrants context ops s := by
  induction ops generalizing s off with
  | nil => exact trivial
  | cons i tail ih =>
    simp only [bodyChecked, Bool.and_eq_true] at check
    obtain ⟨⟨⟨⟨form, straight⟩, kept⟩, fs⟩, more⟩ := check
    have headLive := execute_live_before (i :: tail) s live
    have tailLive := execute_live_before tail (X86.step i s) live
    have nextPC : (X86.step i s).rip = base + BitVec.ofNat 64 (off + i.len) := by
      rw [(allowed_form form).next_pc headLive tailLive straight, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
    refine ⟨?_, ih more (step_rights rights kept headLive) nextPC live⟩
    cases present : forms i with
    | none => simp [present] at fs
    | some operands =>
      have all : operands.all (fitsForm ws (off + i.len) pool) = true := by
        simpa only [present, Option.any_some] using fs
      refine ⟨operands.map (AccessForm.eval s (base + BitVec.ofNat 64 (off + i.len))), ?_, ?_⟩
      · rw [accesses_from_forms i s (allowed_form form), present, Option.map_some, pc, BitVec.add_assoc, ← BitVec.ofNat_add]
      · intro a found
        obtain ⟨f, member, rfl⟩ := List.mem_map.mp found
        exact checked_forms rights f (List.all_eq_true.mp all f member)

private theorem checked_forms_agree {ws : List AddressWindow} {pool : Bool} {base : Val} {next : Nat}
    {s t : Cpu} (same : ∀ w ∈ ws, s.regs.get w.reg = t.regs.get w.reg)
    (f : AccessForm) (checked : fitsForm ws next pool f = true) :
    f.eval s (base + BitVec.ofNat 64 next) = f.eval t (base + BitVec.ofNat 64 next) := by
  simp only [fitsForm, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at checked
  rcases checked.2 with ⟨w, member, fit⟩ | ⟨_, fit⟩
  · rw [window_eval s _ w f checked.1 fit, window_eval t _ w f checked.1 fit, same w member]
  · rw [pool_eval s base next f checked.1 fit, pool_eval t base next f checked.1 fit]

private theorem body_observes {ws : List AddressWindow} {pool : Bool} {base : Val} {off : Nat} {s t : Cpu} {ops : List Instr}
    (checked : bodyChecked ws pool off ops = true)
    (same : ∀ w ∈ ws, s.regs.get w.reg = t.regs.get w.reg)
    (pc : s.rip = base + BitVec.ofNat 64 off) (pc' : t.rip = base + BitVec.ofNat 64 off)
    (live : (execute ops s).ms = none) (live' : (execute ops t).ms = none) :
    observe ops s = observe ops t := by
  induction ops generalizing s t off with
  | nil => rfl
  | cons i tail ih =>
    simp only [bodyChecked, Bool.and_eq_true] at checked
    obtain ⟨⟨⟨⟨form, straight⟩, kept⟩, fs⟩, more⟩ := checked
    have headLive := execute_live_before (i :: tail) s live
    have headLive' := execute_live_before (i :: tail) t live'
    have tailLive := execute_live_before tail (X86.step i s) live
    have tailLive' := execute_live_before tail (X86.step i t) live'
    have next (a : Cpu) (alive : a.ms = none) (after : (X86.step i a).ms = none)
        (here : a.rip = base + BitVec.ofNat 64 off) : (X86.step i a).rip = base + BitVec.ofNat 64 (off + i.len) := by
      rw [(allowed_form form).next_pc alive after straight, here, BitVec.add_assoc, ← BitVec.ofNat_add]
    have keep (w : AddressWindow) (member : w ∈ ws) : (X86.step i s).regs.get w.reg = (X86.step i t).regs.get w.reg := by
      have reg := List.all_eq_true.mp kept w member
      rw [keeps_address s i w.reg reg headLive, keeps_address t i w.reg reg headLive', same w member]
    have operands : dataAccesses s i = dataAccesses t i := by
      rw [accesses_from_forms i s (allowed_form form), accesses_from_forms i t (allowed_form form), pc, pc',
        BitVec.add_assoc, ← BitVec.ofNat_add]
      cases present : forms i with
      | none => rfl
      | some operands =>
        have checks : operands.all (fitsForm ws (off + i.len) pool) = true := by
          simpa only [present, Option.any_some] using fs
        simp only [Option.map_some, Option.some.injEq]
        apply List.map_congr_left
        intro f member
        exact checked_forms_agree same f (List.all_eq_true.mp checks f member)
    simp only [observe, pc, pc', operands, ih more keep (next s headLive tailLive pc) (next t headLive' tailLive' pc') live live']

def operandWindows : List AddressWindow := [⟨.rsi, false, 48⟩, ⟨.rbx, false, 48⟩]
def outputWindows : List AddressWindow := [⟨.rdi, true, 48⟩]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem rounds_grants {context : Authority} {base : Val} {s : Cpu}
    (rights : BodyRights context base operandWindows true s) (pc : s.rip = base + 48#64)
    (live : (execute (roundSequence 48 roundPlan) s).ms = none) :
    DataGrants context (roundSequence 48 roundPlan) s :=
  body_grants (by decide +kernel) rights pc live

set_option maxRecDepth 20000 in
set_option maxHeartbeats 22000000 in
theorem rounds_observe {base : Val} {s t : Cpu} (same : ∀ w ∈ operandWindows, s.regs.get w.reg = t.regs.get w.reg)
    (pc : s.rip = base + 48#64) (pc' : t.rip = base + 48#64)
    (live : (execute (roundSequence 48 roundPlan) s).ms = none)
    (live' : (execute (roundSequence 48 roundPlan) t).ms = none) :
    observe (roundSequence 48 roundPlan) s = observe (roundSequence 48 roundPlan) t :=
  body_observes (pool := true) (by decide +kernel) same pc pc' live live'

theorem reduction_grants {context : Authority} {base : Val} {s : Cpu}
    (rights : BodyRights context base [] true s) (pc : s.rip = base + 1967#64) (live : (execute reductionCode s).ms = none) :
    DataGrants context reductionCode s :=
  body_grants (by decide +kernel) rights pc live

theorem reduction_observe {base : Val} {s t : Cpu}
    (pc : s.rip = base + 1967#64) (pc' : t.rip = base + 1967#64)
    (live : (execute reductionCode s).ms = none) (live' : (execute reductionCode t).ms = none) :
    observe reductionCode s = observe reductionCode t :=
  body_observes (ws := []) (pool := true) (by decide +kernel) (by simp) pc pc' live live'

def entrySetup : List Instr := entry.drop 7

def entryWindows : List AddressWindow := [⟨.rsp, true, 8⟩]

theorem entry_setup_grants {context : Authority} {base : Val} {s : Cpu}
    (rights : BodyRights context base entryWindows false s) (pc : s.rip = base + 14#64)
    (live : (execute entrySetup s).ms = none) : DataGrants context entrySetup s :=
  body_grants (by decide +kernel) rights pc live

theorem entry_setup_observe {base : Val} {s t : Cpu} (same : s.regs.get .rsp = t.regs.get .rsp)
    (pc : s.rip = base + 14#64) (pc' : t.rip = base + 14#64)
    (live : (execute entrySetup s).ms = none) (live' : (execute entrySetup t).ms = none) :
    observe entrySetup s = observe entrySetup t := by
  apply body_observes (ws := entryWindows) (pool := false) (by decide +kernel) _ pc pc' live live'
  intro w member
  obtain rfl : w = ⟨.rsp, true, 8⟩ := List.mem_singleton.mp member
  exact same

theorem leave_head_observe {base : Val} {off : Nat} {s t : Cpu}
    (pc : s.rip = base + BitVec.ofNat 64 off) (pc' : t.rip = base + BitVec.ofNat 64 off)
    (live : (execute [clearStatus, releaseSlot] s).ms = none)
    (live' : (execute [clearStatus, releaseSlot] t).ms = none) :
    observe [clearStatus, releaseSlot] s = observe [clearStatus, releaseSlot] t := by
  apply body_observes (ws := []) (pool := false) _ (by simp) pc pc' live live'
  change bodyChecked [] false 0 [clearStatus, releaseSlot] = true
  decide +kernel

theorem store_grants {context : Authority} {base : Val} {off : Nat} {s : Cpu}
    (rights : BodyRights context base outputWindows false s) (pc : s.rip = base + BitVec.ofNat 64 off)
    (live : (execute stores.tail s).ms = none) : DataGrants context stores.tail s :=
  body_grants (show bodyChecked outputWindows false off stores.tail = true from by
    change bodyChecked outputWindows false 0 stores.tail = true
    decide +kernel) rights pc live

theorem store_observe {base : Val} {off : Nat} {s t : Cpu} (same : s.regs.get .rdi = t.regs.get .rdi)
    (pc : s.rip = base + BitVec.ofNat 64 off) (pc' : t.rip = base + BitVec.ofNat 64 off)
    (live : (execute stores.tail s).ms = none) (live' : (execute stores.tail t).ms = none) :
    observe stores.tail s = observe stores.tail t := by
  apply body_observes (ws := outputWindows) (pool := false) _ _ pc pc' live live'
  · change bodyChecked outputWindows false 0 stores.tail = true
    decide +kernel
  · intro w member
    obtain rfl : w = ⟨.rdi, true, 48⟩ := List.mem_singleton.mp member
    exact same

end Crypto.BlsFpMul.X86_64.ADX
