import Proofs.AES128CTR.X86FixedAccess

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (AccessForm Event)
open Crypto.Poly1305.X86_64 (execute_live_before)

structure PublicRegisters (known : List GPR) (s t : Cpu) : Prop where
  pc : s.rip = t.rip
  values : ∀ r ∈ known, s.regs.get r = t.regs.get r

theorem PublicRegisters.restrict {known selected : List GPR} {s t : Cpu}
    (same : PublicRegisters known s t) (subset : selected ⊆ known) : PublicRegisters selected s t :=
  ⟨same.pc, fun r member => same.values r (subset member)⟩

local instance : LawfulBEq GPR where
  eq_of_beq := by intro a b h; cases a <;> cases b <;> first | rfl | cases h
  rfl := by intro a; cases a <;> rfl

def publicAddress (known : List GPR) (form : AccessForm) : Bool :=
  form.ea.seg.isNone &&
    (form.ea.ripRel || (form.ea.base.all known.contains && form.ea.index.all known.contains))

private theorem public_address {known : List GPR} {s t : Cpu} (same : PublicRegisters known s t)
    (form : AccessForm) (check : publicAddress known form = true) (len : Nat) :
    form.eval s (s.rip + BitVec.ofNat 64 len) = form.eval t (t.rip + BitVec.ofNat 64 len) := by
  simp only [publicAddress, Bool.and_eq_true, Bool.or_eq_true] at check
  obtain ⟨seg, rel | ⟨base, index⟩⟩ := check
  · simp only [AccessForm.eval, Ea.addr, Ea.offset, Option.isNone_iff_eq_none.mp seg, rel, if_true, same.pc]
  · have baseEq : (form.ea.base.map s.regs.get).getD 0 = (form.ea.base.map t.regs.get).getD 0 := by
      cases found : form.ea.base with
      | none => rfl
      | some r => exact same.values r (List.contains_iff_mem.mp (by simpa [found] using base))
    have indexEq : (form.ea.index.map (fun r => s.regs.get r * form.ea.scale.toVal)).getD 0 =
        (form.ea.index.map (fun r => t.regs.get r * form.ea.scale.toVal)).getD 0 := by
      cases found : form.ea.index with
      | none => rfl
      | some r =>
        apply congrArg (· * form.ea.scale.toVal)
        exact same.values r (List.contains_iff_mem.mp (by simpa [found] using index))
    unfold AccessForm.eval Ea.addr Ea.offset
    simp only [Option.isNone_iff_eq_none.mp seg, same.pc]
    split
    · rfl
    · cases left : form.ea.base <;> cases right : form.ea.index <;> simp_all

def publicAccesses (known : List GPR) (i : Instr) : Bool :=
  (ctrAccessForms i).any (fun forms => forms.all (publicAddress known))

theorem public_accesses {known : List GPR} {s t : Cpu} (same : PublicRegisters known s t)
    (i : Instr) (form : CtrLocalForm i) (check : publicAccesses known i = true) :
    ctrAccesses s i = ctrAccesses t i := by
  rw [ctr_access_forms i s form, ctr_access_forms i t form]
  cases described : ctrAccessForms i with
  | none => rfl
  | some forms =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.map_congr_left
    intro addr member
    have safe : forms.all (publicAddress known) = true := by simpa only [publicAccesses, described, Option.any_some] using check
    exact public_address same addr (List.all_eq_true.mp safe addr member) i.len

def checkPublicFragment (known : List GPR) (ops : List Instr) : Bool :=
  ops.all (fun i => operationChecked i && linear i && publicAccesses known i && known.all (fun r => keepsRegister r i))

theorem public_fragment {known : List GPR} {s t : Cpu} {ops : List Instr}
    (same : PublicRegisters known s t) (check : checkPublicFragment known ops = true)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none) :
    observations ops s = observations ops t ∧ PublicRegisters known (execute ops s) (execute ops t) := by
  induction ops generalizing s t with
  | nil => exact ⟨rfl, same⟩
  | cons i tail ih =>
    simp only [checkPublicFragment, List.all_cons, Bool.and_eq_true] at check
    obtain ⟨⟨⟨⟨form, straight⟩, accesses⟩, kept⟩, more⟩ := check
    have allowed := operation_checked form
    have first := public_accesses same i allowed accesses
    have left : (execute tail (step i s)).ms = none := liveS
    have right : (execute tail (step i t)).ms = none := liveT
    have next : PublicRegisters known (step i s) (step i t) := by
      refine ⟨?_, ?_⟩
      · rw [allowed.next_pc (execute_live_before (i :: tail) s liveS) (execute_live_before tail _ left) straight,
          allowed.next_pc (execute_live_before (i :: tail) t liveT) (execute_live_before tail _ right) straight, same.pc]
      · intro r mem
        have stable := List.all_eq_true.mp kept r mem
        rw [keeps_register _ _ _ stable, keeps_register _ _ _ stable]
        exact same.values r mem
    obtain ⟨rest, registers⟩ := ih next more left right
    exact ⟨by rw [observations, observations, same.pc, first, rest], registers⟩

theorem public_final_instruction {known : List GPR} {s t : Cpu} {ops : List Instr} {last : Instr}
    (same : PublicRegisters known s t) (check : checkPublicFragment known ops = true)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (noAccess : ∀ u, ctrAccesses u last = some []) :
    observations (ops ++ [last]) s = observations (ops ++ [last]) t := by
  obtain ⟨front, next⟩ := public_fragment same check liveS liveT
  rw [observations_append, observations_append, front]
  congr 1
  simp only [observations, noAccess, next.pc]

theorem public_final_instruction_of_live {known : List GPR} {s t : Cpu} {ops : List Instr} {last : Instr}
    (same : PublicRegisters known s t) (check : checkPublicFragment known ops = true)
    (liveS : (execute (ops ++ [last]) s).ms = none) (liveT : (execute (ops ++ [last]) t).ms = none)
    (noAccess : ∀ u, ctrAccesses u last = some []) :
    observations (ops ++ [last]) s = observations (ops ++ [last]) t := by
  rw [Crypto.Poly1305.X86_64.execute_append] at liveS liveT
  exact public_final_instruction same check (execute_live_before [last] _ liveS) (execute_live_before [last] _ liveT) noAccess

end Crypto.AES128CTR.X86_64
