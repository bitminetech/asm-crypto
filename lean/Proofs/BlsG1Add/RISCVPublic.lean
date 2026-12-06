import Proofs.AES128CTR.RISCV64Fragments
import Proofs.Poly1305.RISCV64TraceFlow

namespace Crypto.BlsG1Add.RISCV64.Public

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.AES128CTR.RISCV64 (Op observations observations_append runDecoded)
open Crypto.Poly1305.RISCV64 (PublicFlow executableAt)

def publicRequirements : Op → List Reg
  | .core op => Crypto.Poly1305.RISCV64.publicRequirements op
  | .loadUnsignedWord _ base _ => [base]
  | .branchNonnegative src _ => [src]
  | _ => []

private def corePublicAfter (op : Crypto.Poly1305.RISCV64.Op) (known : List Reg) : List Reg :=
  match op with
  | .core ext =>
    match ext with
    | .core inner =>
      match inner with
      | .scalar decoded =>
        match decoded.op with
        | .slli dst src _ | .andi dst src _ =>
          let untouched := known.filter (· != dst)
          if known.contains src then dst :: untouched else untouched
        | .auipc dst _ => dst :: known.filter (· != dst)
        | _ => Crypto.Poly1305.RISCV64.publicAfter op known
      | .sub _ _ _ _ | .lui _ _ | .jal _ _ => Crypto.Poly1305.RISCV64.publicAfter op known
    | .addImmediateWord .. => Crypto.Poly1305.RISCV64.publicAfter op known
  | .mul .. | .sltu .. => Crypto.Poly1305.RISCV64.publicAfter op known

def publicAfter (op : Op) (known : List Reg) : List Reg :=
  match op with
  | .core op => corePublicAfter op known
  | .loadUnsignedWord dst _ _ => known.filter (· != dst)
  | .setIfZero dst src | .xorImmediate dst src _ =>
    let untouched := known.filter (· != dst)
    if known.contains src then dst :: untouched else untouched
  | .branchNonnegative .. => known

private theorem advance_put_reg (s : CPU) (width : Nat) (dst r : Reg) (v : Addr) (other : r ≠ dst) :
    ((s.advance width).put dst v).reg r = s.reg r := by
  rw [Crypto.RISCV64.reg_put]
  simp only [other, if_false, Crypto.RISCV64.reg_advance]
  by_cases zero : r = 0
  · subst r; rfl
  · rw [if_neg zero]

private theorem advance_put_public {known : List Reg} {s t : CPU} (same : PublicFlow known s t)
    (dst : Reg) (left right : Addr) (width : Nat := 4) :
    PublicFlow (known.filter (· != dst)) ((s.advance width).put dst left) ((t.advance width).put dst right) := by
  refine ⟨congrArg (· + BitVec.ofNat 64 width) same.pc, ?_⟩
  intro r member
  obtain ⟨inKnown, other⟩ := List.mem_filter.mp member
  have diff := bne_iff_ne.mp other
  rw [advance_put_reg _ _ _ _ _ diff, advance_put_reg _ _ _ _ _ diff]
  exact same.regs r inKnown

private theorem produced_public {known : List Reg} {s t : CPU} (same : PublicFlow known s t)
    (dst src : Reg) (f : Addr → Addr) (width : Nat := 4) :
    PublicFlow (if known.contains src then dst :: known.filter (· != dst) else known.filter (· != dst))
      ((s.advance width).put dst (f (s.reg src))) ((t.advance width).put dst (f (t.reg src))) := by
  have untouched := advance_put_public same dst (f (s.reg src)) (f (t.reg src)) width
  by_cases depends : known.contains src = true
  · rw [if_pos depends]
    refine ⟨untouched.pc, ?_⟩
    intro r seen
    rcases List.mem_cons.mp seen with rfl | rest
    · have args := same.regs src (List.contains_iff_mem.mp depends)
      simp only [Crypto.RISCV64.reg_put, args, if_true]
    · exact untouched.regs r rest
  · rw [if_neg depends]; exact untouched

private theorem public_core_step {known : List Reg} {s t : CPU} (same : PublicFlow known s t)
    (op : Crypto.Poly1305.RISCV64.Op) (enough : (Crypto.Poly1305.RISCV64.publicRequirements op).all known.contains = true) :
    op.accesses s = op.accesses t ∧ PublicFlow (corePublicAfter op known) (op.step s) (op.step t) := by
  cases op with
  | mul | sltu => exact Crypto.Poly1305.RISCV64.public_step same _ enough
  | core ext =>
    cases ext with
    | addImmediateWord => exact Crypto.Poly1305.RISCV64.public_step same _ enough
    | core inner =>
      cases inner with
      | sub | lui | jal => exact Crypto.Poly1305.RISCV64.public_step same _ enough
      | scalar op =>
        obtain ⟨decoded, width⟩ := op
        cases decoded <;> try exact Crypto.Poly1305.RISCV64.public_step same _ enough
        case andi dst src imm =>
          exact ⟨congrArg (fun p => [Access.fetch p width]) same.pc, produced_public same dst src (· &&& imm) width⟩
        case slli dst src bits =>
          exact ⟨congrArg (fun p => [Access.fetch p width]) same.pc, produced_public same dst src (· <<< bits.toNat) width⟩
        case auipc dst imm =>
          have stable := advance_put_public same dst (s.pc + imm) (t.pc + imm) width
          refine ⟨congrArg (fun p => [Access.fetch p width]) same.pc, stable.pc, ?_⟩
          intro r member
          rcases List.mem_cons.mp member with rfl | rest
          · change ((s.advance width).put r (s.pc + imm)).reg r = ((t.advance width).put r (t.pc + imm)).reg r
            simp only [Crypto.RISCV64.reg_put, same.pc, if_true]
          · exact stable.regs r rest

theorem public_step {known : List Reg} {s t : CPU} (same : PublicFlow known s t) (op : Op)
    (enough : (publicRequirements op).all known.contains = true) :
    op.accesses s = op.accesses t ∧ PublicFlow (publicAfter op known) (op.step s) (op.step t) := by
  cases op with
  | core op => exact public_core_step same op enough
  | loadUnsignedWord dst base off =>
    have pointer := same.regs base (List.contains_iff_mem.mp (List.all_eq_true.mp enough base (by simp [publicRequirements])))
    exact ⟨by simp [Op.accesses, same.pc, pointer], advance_put_public same dst _ _⟩
  | setIfZero dst src =>
    exact ⟨by simp [Op.accesses, same.pc], produced_public same dst src (fun v => if v = 0 then 1 else 0)⟩
  | xorImmediate dst src imm =>
    exact ⟨by simp [Op.accesses, same.pc], produced_public same dst src (· ^^^ imm)⟩
  | branchNonnegative src disp =>
    have control := same.regs src (List.contains_iff_mem.mp (List.all_eq_true.mp enough src (by simp [publicRequirements])))
    refine ⟨by simp [Op.accesses, same.pc], ?_⟩
    simp only [Op.step, publicAfter, control]
    split <;> exact ⟨congrArg (· + _) same.pc, same.regs⟩

def publicPath : List Op → List Reg → Option (List Reg)
  | [], known => some known
  | op :: rest, known =>
    if (publicRequirements op).all known.contains then publicPath rest (publicAfter op known) else none

theorem public_path {ops : List Op} {known after : List Reg} {s t : CPU}
    (checked : publicPath ops known = some after) (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow after (runDecoded ops s) (runDecoded ops t) := by
  induction ops generalizing known s t with
  | nil => exact ⟨rfl, Option.some.inj checked ▸ same⟩
  | cons op tail ih =>
    simp only [publicPath] at checked
    split at checked
    · rename_i enough
      have next := public_step same op enough
      have rest := ih checked next.2
      exact ⟨congrArg₂ List.cons next.1 rest.1, rest.2⟩
    · contradiction

theorem public_fragment {ops : List Op} {known selected : List Reg} {s t : CPU}
    (checked : (publicPath ops known).any (fun after => selected.all after.contains) = true)
    (same : PublicFlow known s t) :
    observations ops s = observations ops t ∧ PublicFlow selected (runDecoded ops s) (runDecoded ops t) := by
  cases result : publicPath ops known with
  | none => simp [result] at checked
  | some after =>
    have keep : selected.all after.contains = true := by simpa only [result, Option.any_some] using checked
    obtain ⟨trace, agreement⟩ := public_path result same
    exact ⟨trace, agreement.pc, fun r member => agreement.regs r (List.contains_iff_mem.mp (List.all_eq_true.mp keep r member))⟩

theorem public_final_fetch {ops : List Op} {last : Op} {known : List Reg} {s t : CPU}
    (checked : (publicPath ops known).isSome = true) (same : PublicFlow known s t)
    (fetch : ∀ u, last.accesses u = [.fetch u.pc last.width]) :
    observations (ops ++ [last]) s = observations (ops ++ [last]) t := by
  have prefixCheck : (publicPath ops known).any (fun (_ : List Reg) => true) = true := by
    cases out : publicPath ops known <;> simp_all
  obtain ⟨trace, cursor, _⟩ := public_fragment (selected := []) prefixCheck same
  rw [observations_append, observations_append, trace]
  simp only [observations, fetch, cursor]

end Crypto.BlsG1Add.RISCV64.Public
