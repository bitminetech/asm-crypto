import Proofs.AES128CTR.X86Fragments
import Proofs.AES128CTR.X86SboxRegisters
import Proofs.Poly1305.X86BlocksAccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (accessForms AccessForm dataAccesses_forms)
open Crypto.Poly1305.X86_64 (DataPermitted)

def ctrAccessForms (i : Instr) : Option (List AccessForm) :=
  match i.op with
  | .un .not .q (.reg _ false) | .setcc .ne (.reg .rdx false) | .cmov .b .q .rcx (.reg .r13 false) => some []
  | .call (.rel _) => some [⟨true, {base := some .rsp, disp := -8}, 8⟩]
  | _ => accessForms i

theorem ctr_access_forms (i : Instr) (s : Cpu) (known : CtrLocalForm i) :
    ctrAccesses s i = (ctrAccessForms i).map (List.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len))) := by
  cases known with
  | scalar sample =>
    have same : ctrAccessForms i = accessForms i := by
      obtain ⟨op, span⟩ := i
      obtain ⟨form, shape⟩ := sample
      change op = form.op at shape
      subst op
      cases form <;> try rfl
      rename_i flag _ _
      cases flag <;> rfl
    rw [ctr_scalar_accesses sample, dataAccesses_forms _ _ sample, same]
  | call d shape =>
    subst i
    simp [ctrAccesses, Crypto.HMACSHA256.X86_64.localAccesses, ctrAccessForms, AccessForm.eval, Ea.addr, Ea.offset, BitVec.sub_eq_add_neg]
  | select shape | complement _ shape | lastRound shape => subst i; rfl

local instance : LawfulBEq GPR where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

def fixedAddress (form : AccessForm) (regs : List GPR) : Bool :=
  (form.ea.base.all (fun r => regs.contains r)) && (form.ea.index.all (fun r => regs.contains r)) &&
    !form.ea.ripRel && form.ea.seg.isNone

private theorem address_agrees (form : AccessForm) (regs : List GPR) (fixed : fixedAddress form regs = true)
    (s t : Cpu) (kept : ∀ r ∈ regs, t.regs.get r = s.regs.get r) (nr mr : Val) :
    form.eval t nr = form.eval s mr := by
  have flags := fixed
  simp only [fixedAddress, Bool.and_eq_true, Bool.not_eq_true'] at flags
  obtain ⟨⟨⟨base, index⟩, relative⟩, segment⟩ := flags
  have noSegment := Option.isNone_iff_eq_none.mp segment
  unfold AccessForm.eval Ea.addr Ea.offset
  simp only [noSegment, relative, Bool.false_eq_true, if_false]
  have baseEq : (form.ea.base.map t.regs.get).getD 0 = (form.ea.base.map s.regs.get).getD 0 := by
    cases found : form.ea.base with
    | none => rfl
    | some r => exact kept r (List.contains_iff_mem.mp (by simpa [found] using base))
  have indexEq : (form.ea.index.map (fun r => t.regs.get r * form.ea.scale.toVal)).getD 0 =
      (form.ea.index.map (fun r => s.regs.get r * form.ea.scale.toVal)).getD 0 := by
    cases found : form.ea.index with
    | none => rfl
    | some r =>
      exact congrArg (· * form.ea.scale.toVal) (kept r (List.contains_iff_mem.mp (by simpa [found] using index)))
  cases left : form.ea.base <;> cases right : form.ea.index <;> simp_all

def fixedOperands (regs : List GPR) (i : Instr) : Bool :=
  operationChecked i && (regs.all fun r => keepsRegister r i) &&
    (ctrAccessForms i).any (fun forms => forms.all (fun f => fixedAddress f regs))

theorem DataGrants.of_fixed {a : Authority} (ops : List Instr) (s : Cpu) (regs : List GPR)
    (checked : ops.all (fixedOperands regs) = true)
    (allowed : ∀ i ∈ ops, ∀ f ∈ (ctrAccessForms i).getD [], DataPermitted a (f.eval s 0)) :
    DataGrants a ops s := by
  induction ops generalizing s with
  | nil => exact True.intro
  | cons i tail ih =>
    simp only [List.all_cons, Bool.and_eq_true, fixedOperands] at checked
    obtain ⟨⟨⟨known, kept⟩, forms⟩, rest⟩ := checked
    have stable (r : GPR) (member : r ∈ regs) : (step i s).regs.get r = s.regs.get r :=
      keeps_register s r i (List.all_eq_true.mp kept r member)
    cases describe : ctrAccessForms i with
    | none => simp [describe] at forms
    | some operands =>
      have check : operands.all (fun f => fixedAddress f regs) = true := by simpa only [describe, Option.any_some] using forms
      refine ⟨⟨operands.map (AccessForm.eval s (s.rip + BitVec.ofNat 64 i.len)), ?_, ?_⟩, ih (step i s) rest ?_⟩
      · rw [ctr_access_forms i s (operation_checked known), describe, Option.map_some]
      · intro access present
        obtain ⟨f, hit, rfl⟩ := List.mem_map.mp present
        rw [address_agrees f regs (List.all_eq_true.mp check f hit) s s (fun _ _ => rfl) _ 0]
        apply allowed i List.mem_cons_self
        simpa only [describe, Option.getD_some] using hit
      · intro j found f member
        have check' := List.all_eq_true.mp rest j found
        simp only [fixedOperands, Bool.and_eq_true] at check'
        have same : fixedAddress f regs = true := by
          cases d : ctrAccessForms j with
          | none => simp [d] at member
          | some ops => exact List.all_eq_true.mp (by simpa only [d, Option.any_some] using check'.2) f (by simpa only [d, Option.getD_some] using member)
        rw [address_agrees f regs same s (step i s) stable 0 0]
        exact allowed j (List.mem_cons_of_mem _ found) f member

end Crypto.AES128CTR.X86_64
