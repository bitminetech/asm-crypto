import Proofs.KzgBitReversal.RISCV64Serial
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.Poly1305.RISCV64 (Op execute PublicFlow publicRequirements observations)

def trackedExpression : Op → Option (Reg × List Reg)
  | .core (.core (.scalar ⟨.add dst a b, _⟩)) => some (dst, [a, b])
  | .core (.core (.scalar ⟨.addi dst a _, _⟩)) => some (dst, [a])
  | .core (.core (.scalar ⟨.srli dst src _, _⟩)) |
    .core (.core (.scalar ⟨.slli dst src _, _⟩)) |
    .core (.core (.scalar ⟨.andi dst src _, _⟩)) => some (dst, [src])
  | .core (.core (.scalar ⟨.or dst a b, _⟩)) | .mul _ dst a b => some (dst, [a, b])
  | _ => none

def trackedAfter (op : Op) (known : List Reg) : List Reg :=
  match op.target with
  | none => known
  | some d =>
    let unchanged := known.filter (· != d)
    match trackedExpression op with
    | some (_, operands) => if operands.all known.contains then d :: unchanged else unchanged
    | none => unchanged

private theorem expression_tracked (op : Op) {s t : CPU} {dst : Reg} {args : List Reg}
    (shape : trackedExpression op = some (dst, args))
    (values : ∀ r ∈ args, s.reg r = t.reg r) :
    op.target = some dst ∧ (op.step s).reg dst = (op.step t).reg dst := by
  cases op with
  | sltu => cases shape
  | mul hi d a b =>
    have details : (d, [a, b]) = (dst, args) := Option.some.inj shape
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj details
    have one := values a (by simp)
    have two := values b (by simp)
    exact ⟨rfl, by simp [Op.step, one, two]⟩
  | core ext =>
    cases ext with
    | addImmediateWord => cases shape
    | core inner =>
      cases inner with
      | sub | lui | jal => cases shape
      | scalar instruction =>
        obtain ⟨inst, n⟩ := instruction
        cases inst
        case add a b c =>
          have details : (a, [b, c]) = (dst, args) := Option.some.inj shape
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj details
          have one := values b (by simp)
          have two := values c (by simp)
          refine ⟨rfl, ?_⟩
          simp [Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
            Crypto.RISCV64.Instruction.step, one, two]
        case addi a b k =>
          have details : (a, [b]) = (dst, args) := Option.some.inj shape
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj details
          have one := values b (by simp)
          refine ⟨rfl, ?_⟩
          simp [Op.step, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
            Crypto.RISCV64.Instruction.step, one]
        case «or» a b c =>
          have details : (a, [b, c]) = (dst, args) := Option.some.inj shape
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj details
          have one := values b (by simp)
          have two := values c (by simp)
          exact ⟨rfl, by simp [Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, one, two]⟩
        case srli a b k | slli a b k | andi a b k =>
          have details : (a, [b]) = (dst, args) := Option.some.inj shape
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj details
          have one := values b (by simp)
          exact ⟨rfl, by simp [Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, one]⟩
        all_goals cases shape

theorem tracked_step {known : List Reg} {s t : CPU} (same : PublicFlow known s t) (op : Op)
    (enough : (publicRequirements op).all known.contains = true) :
    op.accesses s = op.accesses t ∧ PublicFlow (trackedAfter op known) (op.step s) (op.step t) := by
  have basic := Crypto.Poly1305.RISCV64.public_step same op enough
  refine ⟨basic.1, basic.2.pc, ?_⟩
  intro r seen
  have keep (unchanged : op.target ≠ some r) (inKnown : r ∈ known) :
      (op.step s).reg r = (op.step t).reg r := by
    rw [op.keeps_register _ _ unchanged, op.keeps_register _ _ unchanged]
    exact same.regs r inKnown
  unfold trackedAfter at seen
  cases target : op.target with
  | none => exact keep (by simp [target]) (by simpa only [target] using seen)
  | some dst =>
    have retained (member : r ∈ known.filter (· != dst)) : (op.step s).reg r = (op.step t).reg r := by
      obtain ⟨inKnown, other⟩ := List.mem_filter.mp member
      apply keep _ inKnown
      intro eq
      exact (bne_iff_ne.mp other) (Option.some.inj (eq.symm.trans target))
    simp only [target] at seen
    split at seen
    · rename_i actual arguments expression
      by_cases inputs : arguments.all known.contains = true
      · rw [if_pos inputs, List.mem_cons] at seen
        rcases seen with rfl | rest
        · have parts := expression_tracked (s := s) (t := t) op expression
            (fun i hi => same.regs i (List.contains_iff_mem.mp (List.all_eq_true.mp inputs i hi)))
          have eq := Option.some.inj (target.symm.trans parts.1)
          rw [eq]
          exact parts.2
        · exact retained rest
      · rw [if_neg inputs] at seen
        exact retained seen
    · exact retained seen

def trackedPath : List Op → List Reg → Option (List Reg)
  | [], known => some known
  | op :: rest, known =>
    if (publicRequirements op).all known.contains then trackedPath rest (trackedAfter op known) else none

theorem trackedPath_append {a b : List Op} {input mid out : List Reg}
    (front : trackedPath a input = some mid) (back : trackedPath b mid = some out) :
    trackedPath (a ++ b) input = some out := by
  induction a generalizing input with
  | nil => simpa [trackedPath] using (Option.some.inj front).symm ▸ back
  | cons op rest ih =>
    simp only [trackedPath] at front
    split at front
    · rename_i enough
      simp only [List.cons_append, trackedPath, if_pos enough]
      exact ih front
    · contradiction

theorem tracked_path {ops : List Op} {known after : List Reg} {s t : CPU}
    (checked : trackedPath ops known = some after) (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow after (execute ops s) (execute ops t) := by
  induction ops generalizing known s t with
  | nil =>
    have eq : known = after := Option.some.inj checked
    exact ⟨rfl, eq ▸ same⟩
  | cons op tail ih =>
    simp only [trackedPath] at checked
    split at checked
    · rename_i enough
      have next := tracked_step same op enough
      have rest := ih checked next.2
      exact ⟨congrArg₂ List.cons next.1 rest.1, rest.2⟩
    · contradiction

end Crypto.KzgBitReversal.RISCV64
