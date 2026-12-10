import Proofs.Ed25519ScalarAdd.X86Replay
import Proofs.AES128CTR.X86SboxMultiplyReplay

namespace Crypto.Ed25519.ScalarAdd.X86_64

open Crypto.P256.ModAdd Crypto.P256.ModAdd.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (DataAccess)
open Crypto.X86_64 (AccessForm Event dataAccesses_forms)
open Crypto.ChaCha20.X86_64 (execute returnInstr)
open Crypto.AES128CTR.X86_64 (PublicRegisters keepsRegister keeps_register wordWindow word_window_grant)
open Crypto.Poly1305.X86_64 (DataPermitted execute_live_before step_add_operand step_adc_operand)

private def forms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .cmov _ .q _ (.mem a) => some [⟨false, a, 8⟩]
  | .cmov _ .q _ (.reg _ false) => some []
  | _ => Crypto.X86_64.accessForms i

private theorem matches_forms (s : Cpu) (i : Instr) (form : LocalForm i) :
    dataAccesses s i = (forms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  cases form with
  | select _ _ _ _ _ shape => subst i; rfl
  | selectRegister _ _ _ _ shape => subst i; rfl
  | scalar known =>
    rw [scalar_accesses known, dataAccesses_forms i s known]
    have same : forms i = Crypto.X86_64.accessForms i := by
      obtain ⟨op, width⟩ := i
      obtain ⟨f, shape⟩ := known
      change op = f.op at shape
      subst op
      cases f <;> rfl
    rw [same]

private def keeps (r : GPR) (i : Instr) : Bool :=
  match i.op with
  | .bin .add .q (.reg dst false) src | .bin .adc .q (.reg dst false) src
  | .bin .sub .q (.reg dst false) src | .bin .sbb .q (.reg dst false) src =>
    decide (dst ≠ r) && !src.locked
  | .cmov _ .q dst (.mem a) => decide (dst ≠ r) && !a.lock
  | .bin .test .q (.reg _ false) (.reg _ false) => true
  | _ => keepsRegister r i

set_option maxHeartbeats 1000000 in
private theorem keeps_register_value (r : GPR) (i : Instr) (s : Cpu)
    (safe : keeps r i = true) (live : s.ms = none) : (step i s).regs.get r = s.regs.get r := by
  obtain ⟨op, width⟩ := i
  unfold keeps at safe
  split at safe
  all_goals
    first
    | exact keeps_register s r _ safe
    | rename_i shape
      change op = .bin .test .q (.reg _ false) (.reg _ false) at shape
      subst op
      simp [step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.setRip, Cpu.setFlags, Cpu.undefBit]
    | rename_i shape
      change op = _ at shape
      subst op
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at safe
      obtain ⟨neq, unlocked⟩ := safe
      first | rw [step_add_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, unlocked, Operand.isMem])]
            | rw [step_adc_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, unlocked, Operand.isMem])]
            | rw [step_sub_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, unlocked, Operand.isMem])]
            | rw [step_sbb_operand _ _ _ _ live (by simp [Op.lockIllegal, Op.anyLocked, unlocked, Operand.isMem])]
            | simp [step, Cpu.stopped, live, Op.lockIllegal, unlocked, Cpu.setReg, Cpu.setRip, Regs.get_set_ne, neq]
      first | exact Regs.get_set_ne _ _ _ _ neq | done

def addressRegisters : List GPR := [.rcx, .rdi, .rsi, .rdx, .rsp]

private def window (f : AccessForm) : Bool :=
  wordWindow .rcx 32 true f || wordWindow .rcx 32 false f ||
  wordWindow .rdi 32 false f || wordWindow .rsi 32 false f ||
  wordWindow .rdx 32 false f || wordWindow .rsp 8 false f

private theorem word_window_public {s t : Cpu} (r : GPR) (n : Nat) (write : Bool) (f : AccessForm)
    (check : wordWindow r n write f = true) (same : s.regs.get r = t.regs.get r) (pc nextPc : Val) :
    f.eval s pc = f.eval t nextPc := by
  have fields := check
  simp only [wordWindow, Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at fields
  obtain ⟨⟨⟨⟨⟨⟨base, index⟩, rel⟩, seg⟩, _⟩, _⟩, _⟩ := fields
  have ptr : f.ea.base = some r := by
    cases h : f.ea.base with
    | none => simp [h] at base
    | some q =>
      have eq : (q == r) = true := by simpa [h] using base
      cases q <;> cases r <;> first | rfl | cases eq
  simp [AccessForm.eval, Ea.addr, Ea.offset, ptr, rel, Option.isNone_iff_eq_none.mp index,
    Option.isNone_iff_eq_none.mp seg, same]

private theorem window_public {s t : Cpu} (f : AccessForm)
    (test : window f = true) (same : ∀ r ∈ addressRegisters, s.regs.get r = t.regs.get r)
    (pc nextPc : Val) : f.eval s pc = f.eval t nextPc := by
  simp only [window, Bool.or_eq_true] at test
  rcases test with ((((inOutput | readOutput) | inLeft) | inRight) | inModulus) | inStack
  · exact word_window_public _ _ _ _ inOutput (same _ (by simp [addressRegisters])) pc nextPc
  · exact word_window_public _ _ _ _ readOutput (same _ (by simp [addressRegisters])) pc nextPc
  · exact word_window_public _ _ _ _ inLeft (same _ (by simp [addressRegisters])) pc nextPc
  · exact word_window_public _ _ _ _ inRight (same _ (by simp [addressRegisters])) pc nextPc
  · exact word_window_public _ _ _ _ inModulus (same _ (by simp [addressRegisters])) pc nextPc
  · exact word_window_public _ _ _ _ inStack (same _ (by simp [addressRegisters])) pc nextPc

structure Windows (a : Authority) (s : Cpu) : Prop where
  output : ∀ off, off + 8 ≤ 32 → DataPermitted a ⟨true, s.regs.get .rcx + BitVec.ofNat 64 off, 8⟩
  readOutput : ∀ off, off + 8 ≤ 32 → DataPermitted a ⟨false, s.regs.get .rcx + BitVec.ofNat 64 off, 8⟩
  left : ∀ off, off + 8 ≤ 32 → DataPermitted a ⟨false, s.regs.get .rdi + BitVec.ofNat 64 off, 8⟩
  right : ∀ off, off + 8 ≤ 32 → DataPermitted a ⟨false, s.regs.get .rsi + BitVec.ofNat 64 off, 8⟩
  modulus : ∀ off, off + 8 ≤ 32 → DataPermitted a ⟨false, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩
  stack : ∀ off, off + 8 ≤ 8 → DataPermitted a ⟨false, s.regs.get .rsp + BitVec.ofNat 64 off, 8⟩

private theorem Windows.transfer {a : Authority} {s t : Cpu} (w : Windows a s)
    (same : ∀ r ∈ addressRegisters, t.regs.get r = s.regs.get r) : Windows a t := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro off good; rw [same .rcx (by simp [addressRegisters])]; exact w.output off good
  · intro off good; rw [same .rcx (by simp [addressRegisters])]; exact w.readOutput off good
  · intro off good; rw [same .rdi (by simp [addressRegisters])]; exact w.left off good
  · intro off good; rw [same .rsi (by simp [addressRegisters])]; exact w.right off good
  · intro off good; rw [same .rdx (by simp [addressRegisters])]; exact w.modulus off good
  · intro off good; rw [same .rsp (by simp [addressRegisters])]; exact w.stack off good

private theorem Windows.grant {a : Authority} {s : Cpu} (w : Windows a s) (f : AccessForm)
    (test : window f = true) : DataPermitted a (f.eval s 0) := by
  simp only [window, Bool.or_eq_true] at test
  rcases test with ((((inOutput | readOutput) | inLeft) | inRight) | inModulus) | inStack
  · exact word_window_grant a s _ _ _ f inOutput w.output
  · exact word_window_grant a s _ _ _ f readOutput w.readOutput
  · exact word_window_grant a s _ _ _ f inLeft w.left
  · exact word_window_grant a s _ _ _ f inRight w.right
  · exact word_window_grant a s _ _ _ f inModulus w.modulus
  · exact word_window_grant a s _ _ _ f inStack w.stack

private def safeOperands (i : Instr) : Bool := operationChecked i.op && (forms i).any (List.all · window)
private def keepsAddresses (i : Instr) : Bool := addressRegisters.all (fun r => keeps r i)

def checkedPath : List Instr → Bool
  | [] => true
  | i :: tail => safeOperands i && (tail.isEmpty || (Crypto.X86_64.linear i && keepsAddresses i)) && checkedPath tail

private theorem access_grants {a : Authority} {s : Cpu} {i : Instr} (w : Windows a s) (safe : safeOperands i = true) :
    ∃ events, dataAccesses s i = some events ∧ ∀ access ∈ events, DataPermitted a access := by
  simp only [safeOperands, Bool.and_eq_true] at safe
  have observed := matches_forms s i (operation_checked safe.1)
  cases f : forms i with
  | none => simp [f] at safe
  | some operands =>
    have checked : operands.all window = true := by simpa only [f, Option.any_some] using safe.2
    refine ⟨_, observed.trans (by rw [f, Option.map_some]), ?_⟩
    intro access hit
    obtain ⟨form, member, rfl⟩ := List.mem_map.mp hit
    have accepted := List.all_eq_true.mp checked form member
    rw [window_public form accepted (fun _ _ => rfl) _ 0]
    exact w.grant form accepted

theorem data_grants {a : Authority} {s : Cpu} {ops : List Instr} (w : Windows a s)
    (checked : checkedPath ops = true) (live : (execute ops s).ms = none) : DataGrants a ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    simp only [checkedPath, Bool.and_eq_true] at checked
    refine ⟨access_grants w checked.1.1, ?_⟩
    cases tail with
    | nil => exact True.intro
    | cons j rest =>
      have kept : keepsAddresses i = true := by
        have next : (Crypto.X86_64.linear i && keepsAddresses i) = true := by simpa using checked.1.2
        simp only [Bool.and_eq_true] at next
        exact next.2
      have now := execute_live_before (i :: j :: rest) s live
      have stable (r : GPR) (hr : r ∈ addressRegisters) : (step i s).regs.get r = s.regs.get r :=
        keeps_register_value r i s (List.all_eq_true.mp kept r hr) now
      exact ih (w.transfer stable) checked.2 live

private theorem public_accesses {s t : Cpu} (i : Instr) (form : LocalForm i)
    (checked : safeOperands i = true) (same : PublicRegisters addressRegisters s t) :
    dataAccesses s i = dataAccesses t i := by
  rw [matches_forms s i form, matches_forms t i form]
  cases found : forms i with
  | none => rfl
  | some forms =>
    have safe : forms.all window = true := by
      simp only [safeOperands, Bool.and_eq_true, found, Option.any_some] at checked
      exact checked.2
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_congr_left
    intro a hit
    exact window_public a (List.all_eq_true.mp safe a hit) same.values _ _

theorem Replay.public_trace {bytes : List (Array UInt8)} {base : Val} {a : Authority} {s sOut : Cpu}
    {ops : List Instr} {left : List Event} (first : Replay bytes base a s ops left sOut)
    {b : Authority} {t tOut : Cpu} {right : List Event} (second : Replay bytes base b t ops right tOut)
    (checked : checkedPath ops = true) (same : PublicRegisters addressRegisters s t) : left = right := by
  induction first generalizing t tOut right with
  | nil => cases second; rfl
  | @step s sOut i tail left leftMem sLive _ form sAccess _ sRest ih =>
    cases second with
    | @step _ _ _ _ right rightMem tLive _ tForm tAccess _ tRest =>
      simp only [checkedPath, Bool.and_eq_true] at checked
      have access : leftMem = rightMem := Option.some.inj
        (sAccess.symm.trans ((public_accesses i form checked.1.1 same).trans tAccess))
      have head : (s.rip, i, leftMem) = (t.rip, i, rightMem) := by rw [same.pc, access]
      cases tail with
      | nil => cases sRest; cases tRest; rw [head]
      | cons j remain =>
        have preserved : Crypto.X86_64.linear i = true ∧ keepsAddresses i = true := by
          simpa only [List.isEmpty_cons, Bool.false_or, Bool.and_eq_true] using checked.1.2
        have sAfter : (X86.step i s).ms = none := by cases sRest; assumption
        have tAfter : (X86.step i t).ms = none := by cases tRest; assumption
        have next : PublicRegisters addressRegisters (X86.step i s) (X86.step i t) := by
          refine ⟨?_, ?_⟩
          · rw [form.next_pc sLive sAfter preserved.1, tForm.next_pc tLive tAfter preserved.1, same.pc]
          · intro r hr
            have safe := List.all_eq_true.mp preserved.2 r hr
            rw [keeps_register_value r i s safe sLive, keeps_register_value r i t safe tLive, same.values r hr]
        rw [head, ih tRest checked.2 next]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem operands_checked : checkedPath code = true := by decide +kernel

end Crypto.Ed25519.ScalarAdd.X86_64
