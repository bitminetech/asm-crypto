import Proofs.X25519.RISCV64TopReplay
import Proofs.X25519Invert.RISCV64Platform
import Proofs.AES128CTR.RISCV64OperandGrants

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.X25519.Invert.RISCV64 (Op)
open Crypto.AES128CTR.RISCV64 (DataOperand)
open Crypto.Poly1305.RISCV64 (CodeGrants)

theorem accessGrants_append {a b : List Op} {s : CPU} :
    accessGrants (a ++ b) s ↔ accessGrants a s ∧ accessGrants b (run a s) := by
  induction a generalizing s with
  | nil => simp [accessGrants, run]
  | cons op tail ih =>
    simp only [List.cons_append, accessGrants, run, List.foldl_cons]
    rw [ih (s := op.step s)]
    exact and_assoc.symm

theorem symbolicTrace_append {a b : List Op} (s : CPU) :
    symbolicTrace (a ++ b) s = symbolicTrace a s ++ symbolicTrace b (run a s) := by
  induction a generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [List.cons_append, symbolicTrace, run, List.foldl_cons]
    exact congrArg (List.cons (op.accesses s)) (ih (op.step s))

def operand : Op → Option DataOperand
  | .core op => op.memoryOperand
  | .shiftRight .. => none

theorem data_accesses (op : Op) (s : CPU) :
    (op.accesses s).drop 1 = ((operand op).map (·.access s)).toList := by
  cases op with
  | core i => exact i.data_accesses s
  | shiftRight => rfl

theorem no_memory {ops : List Op} (clean : ops.all (fun op => (operand op).isNone) = true) :
    ∀ op ∈ ops, ∀ s, (op.accesses s).drop 1 = [] := by
  intro i hit s
  have absent := Option.isNone_iff_eq_none.mp (List.all_eq_true.mp clean i hit)
  rw [data_accesses, absent]
  rfl

def fixedCheck (regs : List Reg) (ops : List Op) : Bool :=
  ops.all (fun op => ((operand op).map (fun a => regs.contains a.base)).getD true &&
    regs.all (fun r => decide (op.registerTarget ≠ some r)))

private theorem fixed_register {regs : List Reg} {op : Op} {s : CPU}
    (passed : (((operand op).map (fun a => regs.contains a.base)).getD true &&
      regs.all (fun r => decide (op.registerTarget ≠ some r))) = true)
    (r : Reg) (h : r ∈ regs) : (op.step s).reg r = s.reg r :=
  op.keeps_register s r (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp passed).2 r h))

theorem fixed_regs {ops : List Op} {regs : List Reg} {s : CPU}
    (checked : fixedCheck regs ops = true) {r : Reg} (h : r ∈ regs) :
    (run ops s).reg r = s.reg r := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, later⟩ := Bool.and_eq_true_iff.mp checked
    exact (ih later).trans (fixed_register head r h)

theorem fixed_grants {ops : List Op} {regs : List Reg} {s : CPU}
    (checked : fixedCheck regs ops = true)
    (authorized : ∀ op ∈ ops, ∀ a, operand op = some a → (a.access s).permitted s.mem = true) :
    accessGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op tail ih =>
    obtain ⟨head, later⟩ := Bool.and_eq_true_iff.mp checked
    have grant (i : Op) (seen : i ∈ op :: tail) (a : DataOperand) (p : operand i = some a) :
        a.base ∈ regs := by
      have h := Bool.and_eq_true_iff.mp (List.all_eq_true.mp checked i seen)
      simpa only [p, Option.map_some, Option.getD_some, List.contains_iff_mem] using h.1
    refine ⟨?_, ih later ?_⟩
    · rw [data_accesses]
      cases h : operand op with
      | none => rfl
      | some a => simpa only [h, Option.map_some, Option.toList_some, List.all_cons, List.all_nil, Bool.and_true]
          using authorized op List.mem_cons_self a h
    · intro next seen a shape
      have entryGrant := authorized next (List.mem_cons_of_mem _ seen) a shape
      have held := fixed_register (s := s) head a.base (grant next (List.mem_cons_of_mem _ seen) a shape)
      have address := DataOperand.access_of_reg held
      rw [address]
      cases aType : a.access s with
      | fetch pc n =>
        unfold DataOperand.access at aType
        split at aType <;> contradiction
      | read pc w =>
        simp only [aType, Access.permitted, Bool.and_eq_true] at entryGrant ⊢
        exact ⟨entryGrant.1, op_readable op s pc w.bytes entryGrant.2⟩
      | write pc w =>
        simp only [aType, Access.permitted, Bool.and_eq_true] at entryGrant ⊢
        refine ⟨entryGrant.1, ?_⟩
        have same := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s) (fun p => p.w && !p.x) pc w.bytes
        simpa only [Arm64.Memory.canWrite, same] using entryGrant.2

theorem fixed_trace {ops : List Op} {regs : List Reg} {s t : CPU} {off : Nat}
    (checked : fixedCheck regs ops = true) (decode : checkFragment off ops = true)
    (pc : s.pc = t.pc) (pub : ∀ r ∈ regs, s.reg r = t.reg r) :
    symbolicTrace ops s = symbolicTrace ops t := by
  induction ops generalizing off s t with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, later⟩ := Bool.and_eq_true_iff.mp checked
    have pair := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp decode).1
    have first : op.accesses s = op.accesses t := by
      rw [access_head op s, access_head op t, pc, data_accesses, data_accesses]
      cases h : operand op with
      | none => rfl
      | some a =>
        have mem : a.base ∈ regs := by
          have e := (Bool.and_eq_true_iff.mp head).1
          simpa only [h, Option.map_some, Option.getD_some, List.contains_iff_mem] using e
        rw [Option.map_some, Option.map_some, DataOperand.access_of_reg (pub _ mem)]
    cases tail with
    | nil => exact congrArg (· :: []) first
    | cons next rest =>
      have linear : op.linear = true := by simpa only [List.isEmpty_cons, Bool.false_or] using pair.2
      have pos : (op.step s).pc = (op.step t).pc := by rw [op.linear_pc linear s, op.linear_pc linear t, pc]
      have same (r : Reg) (h : r ∈ regs) : (op.step s).reg r = (op.step t).reg r :=
        (fixed_register head r h).trans ((pub r h).trans (fixed_register head r h).symm)
      exact congrArg₂ List.cons first (ih later (Bool.and_eq_true_iff.mp decode).2 pos same)

theorem run_linear_pc {ops : List Op} (s : CPU) (linear : ops.all Op.linear = true) :
    (run ops s).pc = s.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
  induction ops generalizing s with
  | nil => simp [run]
  | cons op tail ih =>
    obtain ⟨one, rest⟩ := Bool.and_eq_true_iff.mp linear
    change (run tail (op.step s)).pc = s.pc + BitVec.ofNat 64 (op.width + (tail.map Op.width).sum)
    rw [ih _ rest, op.linear_pc one s, BitVec.ofNat_add, BitVec.add_assoc]

theorem readonly_step (op : Op) (s : CPU)
    (safe : ((operand op).map (fun a => !a.write)).getD true = true) : (op.step s).mem = s.mem := by
  cases op with
  | shiftRight => rfl
  | core op =>
    cases op with
    | loadUnsignedWord | setIfZero | xorImmediate => rfl
    | branchNonnegative => simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step]; split <;> rfl
    | core poly =>
      cases poly with
      | mul | sltu => rfl
      | core chacha =>
        cases chacha with
        | addImmediateWord => rfl
        | core hmac =>
          cases hmac with
          | sub | lui | jal => rfl
          | scalar i =>
            obtain ⟨inst, w⟩ := i
            cases inst
            case store => contradiction
            case branch =>
              simp only [Op.step, Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.Op.step,
                Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
                Crypto.RISCV64.Instruction.step]
              split <;> rfl
            all_goals rfl

theorem run_readonly_mem {ops : List Op} (s : CPU)
    (safe : ops.all (fun i => ((operand i).map (fun a => !a.write)).getD true) = true) :
    (run ops s).mem = s.mem := by
  induction ops generalizing s with
  | nil => rfl
  | cons op tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp safe
    exact (ih _ rest).trans (readonly_step op s head)

end Crypto.X25519.Ladder.RISCV64
