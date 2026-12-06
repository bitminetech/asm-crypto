import Proofs.SHA512Block.RISCV64FirstRound
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

namespace Crypto.SHA512Block.RISCV64

open Crypto.RISCV64 (Addr CPU Instruction Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.Reference.SHA512Block (State round)

structure RegisterRenaming where
  toReg : Reg → Reg
  injective : Function.Injective toReg
  zero : toReg 0 = 0

def renamable : Op → Bool
  | .core (.core (.scalar ⟨.add .., _⟩))
  | .core (.core (.scalar ⟨.xor .., _⟩))
  | .core (.core (.scalar ⟨.or .., _⟩))
  | .core (.core (.scalar ⟨.and .., _⟩))
  | .core (.core (.scalar ⟨.addi .., _⟩))
  | .core (.core (.scalar ⟨.slli .., _⟩))
  | .core (.core (.scalar ⟨.srli .., _⟩))
  | .core (.core (.scalar ⟨.load .., _⟩)) => true
  | _ => false

def rename (f : Reg → Reg) : Op → Op
  | .core (.core (.scalar ⟨.add d x y, width⟩)) => scalar (.add (f d) (f x) (f y)) width
  | .core (.core (.scalar ⟨.xor d x y, width⟩)) => scalar (.xor (f d) (f x) (f y)) width
  | .core (.core (.scalar ⟨.or d x y, width⟩)) => scalar (.or (f d) (f x) (f y)) width
  | .core (.core (.scalar ⟨.and d x y, width⟩)) => scalar (.and (f d) (f x) (f y)) width
  | .core (.core (.scalar ⟨.addi d x imm, width⟩)) => scalar (.addi (f d) (f x) imm) width
  | .core (.core (.scalar ⟨.slli d x n, width⟩)) => scalar (.slli (f d) (f x) n) width
  | .core (.core (.scalar ⟨.srli d x n, width⟩)) => scalar (.srli (f d) (f x) n) width
  | .core (.core (.scalar ⟨.load size d x imm, width⟩)) => scalar (.load size (f d) (f x) imm) width
  | op => op

structure RegisterView (f : RegisterRenaming) (s t : CPU) : Prop where
  pc : t.pc = s.pc
  memory : t.mem = s.mem
  regs : ∀ r, t.reg (f.toReg r) = s.reg r

private theorem RegisterView.advance {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t)
    (width : Nat) : RegisterView f (s.advance width) (t.advance width) :=
  ⟨by simp [h.pc], by simpa using h.memory, by simpa using h.regs⟩

private theorem RegisterView.put {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t)
    (dst : Reg) (v : Addr) : RegisterView f (s.put dst v) (t.put (f.toReg dst) v) := by
  refine ⟨by simpa using h.pc, by simpa using h.memory, ?_⟩
  intro r
  have eql : f.toReg r = f.toReg dst ↔ r = dst := f.injective.eq_iff
  have zero : f.toReg r = 0 ↔ r = 0 := by
    constructor
    · intro eq
      exact f.injective (eq.trans f.zero.symm)
    · rintro rfl
      exact f.zero
  simp only [Crypto.RISCV64.reg_put, eql, zero, h.regs]

private theorem RegisterView.step {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t)
    (op : Op) (allowed : renamable op = true) : RegisterView f (op.step s) ((rename f.toReg op).step t) := by
  cases op with
  | core first =>
    cases first with
    | core hmac =>
      cases hmac with
      | scalar instruction =>
        obtain ⟨op, width⟩ := instruction
        cases op <;> simp only [renamable, Bool.false_eq_true] at allowed
        all_goals
          simp only [rename, scalar, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
            Crypto.HMACSHA256.RISCV64.Op.step, Instruction.step, h.memory, h.regs]
          exact (h.advance width).put _ _
      | sub | lui | jal => cases allowed
    | addImmediateWord => cases allowed
  | mul | sltu => cases allowed

theorem RegisterView.execute {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t)
    (ops : List Op) (allowed : ops.all renamable = true) :
    RegisterView f (execute ops s) (execute (ops.map (rename f.toReg)) t) := by
  induction ops generalizing s t with
  | nil => exact h
  | cons op rest ih =>
    simp only [List.all_cons, Bool.and_eq_true] at allowed
    exact ih (h.step op allowed.1) allowed.2

def reindexed (f : RegisterRenaming) (s : CPU) : CPU :=
  {s with regs := Vector.ofFn (fun i : Fin 32 => s.reg (f.toReg (BitVec.ofNat 5 i.val)))}

set_option maxHeartbeats 2000000 in
theorem reindexed_view (f : RegisterRenaming) (s : CPU) :
    RegisterView f (reindexed f s) s := by
  unfold reindexed
  constructor
  · rfl
  · rfl
  intro r
  by_cases zero : r = 0
  · subst r
    rw [f.zero]
    simp only [Crypto.RISCV64.reg_zero]
  · symm
    change (if r = 0 then 0 else (reindexed f s).regs[r.toNat]) = _
    rw [if_neg zero]
    simp only [reindexed, Vector.getElem_ofFn, BitVec.ofNat_toNat, BitVec.setWidth_eq]

def workingStateWith (f : RegisterRenaming) (s : CPU) : State :=
  ⟨s.reg (f.toReg 8), s.reg (f.toReg 9), s.reg (f.toReg 18), s.reg (f.toReg 19),
    s.reg (f.toReg 20), s.reg (f.toReg 21), s.reg (f.toReg 22), s.reg (f.toReg 23)⟩

theorem RegisterView.workingState {f : RegisterRenaming} {s t : CPU} (h : RegisterView f s t) :
    workingStateWith f t = workingState s := by
  simp [workingStateWith, RISCV64.workingState, h.regs]

theorem renamedRound_state (f : RegisterRenaming) (s : CPU) :
    let out := execute (firstRound.map (rename f.toReg)) s
    rotatedState (workingStateWith f out) =
      round (s.mem.read64 (s.reg (f.toReg 25))) (s.mem.read64 (s.reg (f.toReg 24)))
        (workingStateWith f s) := by
  let view := reindexed_view f s
  have ran := view.execute firstRound (by decide +kernel)
  dsimp only
  rw [ran.workingState, view.workingState, firstRound_state]
  rw [currentMessage, currentConstant, ← view.memory, ← view.regs 24, ← view.regs 25]

end Crypto.SHA512Block.RISCV64
