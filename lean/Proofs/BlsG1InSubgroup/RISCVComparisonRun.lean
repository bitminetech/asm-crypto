import Proofs.BlsG1InSubgroup.RISCVComparisonPlan
import Proofs.BlsG1InSubgroup.RISCVComparisonEvents
import Proofs.BlsG1InSubgroup.Comparison

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree)
open Crypto.Baseline (CallAccess)
open Crypto.HMACSHA256.RISCV64 (frameSlots)
open Crypto.ARM64.Imported (caller_region_contains_offset canWrite_cells_eq)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

set_option maxRecDepth 24000
set_option maxHeartbeats 14000000

private theorem retain_small {s t : CPU}
    (retained : ∀ r ∈ wrapperRetained, r ≠ 20#5 → t.reg r = s.reg r) :
    t.reg 2#5 = s.reg 2#5 ∧ t.reg 9#5 = s.reg 9#5 ∧ t.reg 18#5 = s.reg 18#5 ∧
      t.reg 19#5 = s.reg 19#5 ∧ t.reg 3#5 = s.reg 3#5 ∧ t.reg 4#5 = s.reg 4#5 := by
  exact ⟨retained 2 (by decide) (by decide),retained 9 (by decide) (by decide),
    retained 18 (by decide) (by decide),retained 19 (by decide) (by decide),
    retained 3 (by decide) (by decide),retained 4 (by decide) (by decide)⟩

theorem retire_comparison {base : Addr} {initial s : CPU} {p q : G1 Fp}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat} {machine : Machine}
    (context : FieldContext base initial s env machine)
    (pc : s.pc = base + 92#64) (align : base.toNat % 2 = 0)
    (values : ArithmeticValues base s (coordinates p.x p.y p.z) G1.beta (pointScratch q.x q.y q.z))
    (destination : s.reg 18#5 = initial.reg 11#5)
    (infinity : s.reg 19#5 = boolWord p.isInfinity)
    (valid : (resultRegion initial).Valid) (link : (initial.reg 1#5).toNat % 2 = 0)
    (write : (Access.write (initial.reg 11#5) .double).permitted s.mem = true)
    (stackApart : (fullStack initial).Disjoint (resultRegion initial))
    (codeApart : (wrapperRegion base).Disjoint (resultRegion initial)) :
    let events := comparisonEvents base s
    ∃ final out, MixedRun env tick machine s events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      out.reg 10#5 = 0#64 ∧ out.reg 2#5 = initial.reg 2#5 ∧ out.pc = initial.reg 1#5 ∧
      out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 ∧
      (∀ slot ∈ frameSlots, out.reg slot.register = initial.reg slot.register) ∧
      out.mem.read64 (initial.reg 11#5) = boolWord (comparison p q) ∧
      (∀ a, (scopeAt base initial).protected a → ¬(fullStack initial).Contains a →
        ¬(resultRegion initial).Contains a → out.mem.cells a = s.mem.cells a) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let pi := coordinates p.x p.y p.z
  let qi := coordinates q.x q.y q.z
  have qz : FieldValue s (s.reg 2#5 + 96#64) q.z := values.work 2 q.z rfl
  obtain ⟨m₁,s₁,r₁,v₁,h₁,_,finite,pc₁,f₁,k₁,a₁⟩ :=
    retire_product_probe (tick := tick) pc align context.wrapper context.wrapper context.wrapperValid
      (BorrowAgreement.refl _ _) context.memory.stackValid context.memory.stackPosition
      context.memory.read_window qz context.ram context.board context.state
  obtain ⟨sp₁,in₁,d₁,i₁,gp₁,tp₁⟩ := retain_small k₁
  have c₁ := context.mark sp₁ in₁ f₁ h₁ v₁
  have w₁ : ArithmeticValues base s₁ pi G1.beta (pointScratch (qi 0) (qi 1) (qi 2)) :=
    values.mark context.memory sp₁ in₁ f₁
  obtain ⟨m₂,s₂,r₂,c₂,h₂,w₂,pc₂,k₂,f₂,a₂⟩ :=
    (x_block pi qi G1.beta).retire (tick := tick + _) pc₁ c₁ w₁
  let e₂ := blockEvents base s₁ [0,1,2,3,4]
  have xl : FieldValue s₂ (s₂.reg 2#5 + 288#64) ((p.x * G1.beta) * (q.z * q.z)) :=
    w₂.work 6 _ (x_operands pi qi G1.beta).1
  have xr : FieldValue s₂ (s₂.reg 2#5 + 240#64) (q.x * (p.z * p.z)) :=
    w₂.work 5 _ (x_operands pi qi G1.beta).2
  have finite₂ := (k₂ 20#5 (by decide)).trans finite
  obtain ⟨m₃,s₃,r₃,v₃,h₃,_,matched,pc₃,f₃,k₃,a₃⟩ :=
    retire_comparison_phase (tick := (tick + _) + e₂.length) pc₂ align c₂.wrapper c₂.wrapper c₂.wrapperValid
      (BorrowAgreement.refl _ _) c₂.memory.stackValid c₂.memory.stackPosition c₂.memory.read_window
      xl xr finite₂ c₂.ram c₂.board c₂.state
  obtain ⟨sp₃,in₃,d₃,i₃,gp₃,tp₃⟩ := retain_small k₃
  have c₃ := c₂.mark sp₃ in₃ f₃ h₃ v₃
  have w₃ := w₂.mark c₂.memory sp₃ in₃ f₃
  obtain ⟨m₄,s₄,r₄,c₄,h₄,w₄,pc₄,k₄,f₄,a₄⟩ :=
    (y_block pi qi G1.beta).retire (tick := (tick + _ + e₂.length + _) ) pc₃ c₃ w₃
  let e₄ := blockEvents base s₃ [5,6,7,8,9]
  have y : FieldValue s₄ (s₄.reg 2#5 + 144#64)
      (p.y * (q.z * q.z * q.z) + q.y * (p.z * p.z * p.z)) := w₄.work 3 _ (y_operand pi qi G1.beta)
  have destination₄ := (k₄ 18#5 (by decide)).trans (d₃.trans ((k₂ 18#5 (by decide)).trans (d₁.trans destination)))
  have infinity₄ := (k₄ 19#5 (by decide)).trans (i₃.trans ((k₂ 19#5 (by decide)).trans (i₁.trans infinity)))
  have good₄ := (k₄ 20#5 (by decide)).trans matched
  have fixed (a : Addr) (held : (scopeAt base initial).protected a) (away : ¬(fullStack initial).Contains a) :
      s₄.mem.cells a = s.mem.cells a :=
    (f₄ a held away).trans ((f₃ a held).trans ((f₂ a held away).trans (f₁ a held)))
  have write₄ : (Access.write (s₄.reg 18#5) .double).permitted s₄.mem = true := by
    rw [destination₄]
    simp only [Access.permitted, Bool.and_eq_true] at write ⊢
    refine ⟨write.1,?_⟩
    rw [canWrite_cells_eq s₄.mem s.mem _ _ (fun j hj => ?_)]
    · exact write.2
    · have inside := caller_region_contains_offset (resultRegion initial) valid j hj
      exact fixed _ (.inr (.inr inside)) (fun h => stackApart _ ⟨h,inside⟩)
  obtain ⟨final,out,r₅,v₅,h₅,status,sp,ret,gp,tp,regs,result,f₅,a₅⟩ :=
    retire_sum_probe_and_finish (tick := tick + _ + e₂.length + _ + e₄.length) pc₄ align c₄.wrapper c₄.wrapper
      (BorrowAgreement.refl _ _) destination₄ valid write₄ infinity₄ good₄ y c₄.memory.stackPosition
      c₄.memory.stackValid stackApart c₄.wrapperValid codeApart c₄.memory.read_window c₄.saved link c₄.ram c₄.board c₄.state
  have ref : out.mem.read64 (initial.reg 11#5) = boolWord (comparison p q) := by
    rw [result]
    simp only [comparison,G1.isInfinity,mul_comm G1.beta p.x,Bool.and_assoc]
  have gpFinal := gp.trans ((k₄ 3#5 (by decide)).trans (gp₃.trans ((k₂ 3#5 (by decide)).trans gp₁)))
  have tpFinal := tp.trans ((k₄ 4#5 (by decide)).trans (tp₃.trans ((k₂ 4#5 (by decide)).trans tp₁)))
  have e₁Eq : productEvents s = productEvents {s with pc := base + 92#64} :=
    product_events_public pc rfl
  have e₂Eq : blockEvents base s₁ [0,1,2,3,4] = blockEvents base s [0,1,2,3,4] :=
    block_events_public _ sp₁ in₁
  have e₃Eq : compareEvents s₂ = compareEvents {s with pc := base + 180#64} :=
    compare_events_public pc₂ ((k₂ 2#5 (by decide)).trans sp₁)
  have e₄Eq : blockEvents base s₃ [5,6,7,8,9] = blockEvents base s [5,6,7,8,9] :=
    block_events_public _ (sp₃.trans ((k₂ 2#5 (by decide)).trans sp₁)) (in₃.trans ((k₂ 9#5 (by decide)).trans in₁))
  have e₅Eq : finishEvents s₄ = finishEvents {s with pc := base + 280#64} :=
    finish_events_public pc₄ ((k₄ 2#5 (by decide)).trans (sp₃.trans ((k₂ 2#5 (by decide)).trans sp₁)))
      ((k₄ 18#5 (by decide)).trans (d₃.trans ((k₂ 18#5 (by decide)).trans d₁)))
  have execution := r₁.append (r₂.append (r₃.append (r₄.append r₅)))
  change MixedRun env tick machine s (productEvents s ++ (blockEvents base s₁ [0,1,2,3,4] ++
    (compareEvents s₂ ++ (blockEvents base s₃ [5,6,7,8,9] ++ finishEvents s₄)))) final out at execution
  rw [e₁Eq,e₂Eq,e₃Eq,e₄Eq,e₅Eq] at execution
  refine ⟨final,out,execution,v₅,
    h₁.trans (h₂.trans (h₃.trans (h₄.trans h₅))),status,sp,ret,gpFinal,tpFinal,regs,ref,
    fun a held away notResult => (f₅ a held notResult).trans (fixed a held away),?_⟩
  intro e seen a hit
  unfold comparisonEvents at seen
  rw [← e₁Eq,← e₂Eq,← e₃Eq,← e₄Eq,← e₅Eq] at seen
  rcases List.mem_append.mp seen with phase | remaining
  · exact a₁ e phase a hit
  rcases List.mem_append.mp remaining with phase | remaining
  · exact a₂ e phase a hit
  rcases List.mem_append.mp remaining with phase | remaining
  · exact a₃ e phase a hit
  rcases List.mem_append.mp remaining with phase | phase
  · exact a₄ e phase a hit
  · exact a₅ e phase a hit

#print axioms retire_comparison

end Crypto.BlsG1InSubgroup.RISCV64
