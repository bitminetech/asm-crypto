import Proofs.Poly1305.RISCV64BlocksGrants

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)

def publicRequirements : Op → List Reg
  | .core (.core (.scalar ⟨.load _ _ r _, _⟩)) | .core (.core (.scalar ⟨.store _ _ r _, _⟩)) => [r]
  | .core (.core (.scalar ⟨.branch _ a b _, _⟩)) => [a, b]
  | .core (.core (.scalar ⟨.ret, _⟩)) => [1#5]
  | _ => []

def publicExpression : Op → Option (Reg × List Reg)
  | .core (.core (.scalar ⟨.add dst a b, _⟩)) => some (dst, [a, b])
  | .core (.core (.scalar ⟨.addi dst a _, _⟩)) => some (dst, [a])
  | _ => none

def publicAfter (op : Op) (known : List Reg) : List Reg :=
  match op.target with
  | none => known
  | some d =>
    let unchanged := known.filter (· != d)
    match publicExpression op with
    | some (_, operands) => if operands.all known.contains then d :: unchanged else unchanged
    | none => unchanged

structure PublicFlow (known : List Reg) (s t : CPU) : Prop where
  pc : s.pc = t.pc
  regs : ∀ r ∈ known, s.reg r = t.reg r

private theorem flow_pc_and_addresses (op : Op) {s t : CPU} (pc : s.pc = t.pc)
    (values : ∀ r ∈ publicRequirements op, s.reg r = t.reg r) :
    op.accesses s = op.accesses t ∧ (op.step s).pc = (op.step t).pc := by
  cases op with
  | mul | sltu => simp [Op.accesses, Op.step, pc]
  | core ext =>
    cases ext with
    | addImmediateWord => simp [Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses,
        Crypto.ChaCha20.RISCV64.Op.step, pc]
    | core inner =>
      cases inner with
      | scalar instruction =>
        obtain ⟨inst, n⟩ := instruction
        cases inst <;>
          simp [Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step,
            Crypto.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.step, pc]
        case load w d b off =>
          rw [values b (by simp [publicRequirements])]
        case store w v b off =>
          rw [values b (by simp [publicRequirements])]
        case branch test a b off =>
          rw [values a (by simp [publicRequirements]), values b (by simp [publicRequirements])]
          split <;> simp [pc]
        case ret =>
          rw [values 1#5 (by simp [publicRequirements])]
      | sub | lui | jal =>
        simp [Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.step, pc]

private theorem expression_public (op : Op) {s t : CPU} {dst : Reg} {args : List Reg}
    (shape : publicExpression op = some (dst, args))
    (values : ∀ r ∈ args, s.reg r = t.reg r) :
    op.target = some dst ∧ (op.step s).reg dst = (op.step t).reg dst := by
  cases op with
  | mul | sltu => cases shape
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
        all_goals cases shape

theorem public_step {known : List Reg} {s t : CPU} (same : PublicFlow known s t) (op : Op)
    (enough : (publicRequirements op).all known.contains = true) :
    op.accesses s = op.accesses t ∧ PublicFlow (publicAfter op known) (op.step s) (op.step t) := by
  have ⟨trace, pc⟩ := flow_pc_and_addresses op same.pc fun r seen =>
    same.regs r (List.contains_iff_mem.mp (List.all_eq_true.mp enough r seen))
  refine ⟨trace, pc, ?_⟩
  intro r seen
  have keep (unchanged : op.target ≠ some r) (inKnown : r ∈ known) :
      (op.step s).reg r = (op.step t).reg r := by
    rw [op.keeps_register _ _ unchanged, op.keeps_register _ _ unchanged]
    exact same.regs r inKnown
  unfold publicAfter at seen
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
        · have parts := expression_public (s := s) (t := t) op expression
            (fun i hi => same.regs i (List.contains_iff_mem.mp (List.all_eq_true.mp inputs i hi)))
          have eq := Option.some.inj (target.symm.trans parts.1)
          rw [eq]
          exact parts.2
        · exact retained rest
      · rw [if_neg inputs] at seen
        exact retained seen
    · exact retained seen

def publicPath : List Op → List Reg → Option (List Reg)
  | [], known => some known
  | op :: rest, known =>
    if (publicRequirements op).all known.contains then publicPath rest (publicAfter op known) else none

theorem publicPath_append {a b : List Op} {input mid out : List Reg}
    (front : publicPath a input = some mid) (back : publicPath b mid = some out) :
    publicPath (a ++ b) input = some out := by
  induction a generalizing input with
  | nil => simpa [publicPath] using (Option.some.inj front).symm ▸ back
  | cons op rest ih =>
    simp only [publicPath] at front
    split at front
    · rename_i enough
      simp only [List.cons_append, publicPath, if_pos enough]
      exact ih front
    · contradiction

def observations : List Op → CPU → List (List Access)
  | [], _ => []
  | op :: rest, s => op.accesses s :: observations rest (op.step s)

theorem Replay.observations_eq {bytes : List (Array UInt8)} {base : Word} {s t : CPU} {ops : List Op}
    {events : List (List Access)} (run : Replay bytes base s ops events t) :
    events = observations ops s := by
  induction run with
  | nil => rfl
  | step _ _ _ ih => simp only [observations, ih]

theorem public_path {ops : List Op} {known after : List Reg} {s t : CPU}
    (checked : publicPath ops known = some after) (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow after (execute ops s) (execute ops t) := by
  induction ops generalizing known s t with
  | nil =>
    have eq : known = after := Option.some.inj checked
    exact ⟨rfl, eq ▸ same⟩
  | cons op tail ih =>
    simp only [publicPath] at checked
    split at checked
    · rename_i enough
      have next := public_step same op enough
      have rest := ih checked next.2
      exact ⟨congrArg₂ List.cons next.1 rest.1, rest.2⟩
    · contradiction

end Crypto.Poly1305.RISCV64
