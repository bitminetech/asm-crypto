import Models.SHA512BlocksImage
import Proofs.SHA512Block.X86FirstRound

namespace Crypto.SHA512Block.X86_64

open X86
open Crypto.X86_64 (DataState project decodeAt)
open Crypto.Reference.SHA512Block (State Word round)

def previousRole : GPR → GPR
  | .r8 => .r15 | .r9 => .r8 | .r10 => .r9 | .r11 => .r10
  | .r12 => .r11 | .r13 => .r12 | .r14 => .r13 | .r15 => .r14
  | r => r

def roundRole : Nat → GPR → GPR
  | 0 => id
  | n + 1 => fun r => roundRole n (previousRole r)

private theorem role_injective (n : Nat) : Function.Injective (roundRole n) := by
  induction n with
  | zero => exact fun _ _ eq => eq
  | succ n ih =>
    intro x y eq
    have same := ih eq
    cases x <;> cases y <;> simp_all [previousRole]

private theorem fixed_roles (n : Nat) :
    roundRole n .rsp = .rsp ∧ roundRole n .rcx = .rcx ∧ roundRole n .rbp = .rbp := by
  induction n with
  | zero => exact ⟨rfl, rfl, rfl⟩
  | succ _ ih => exact ih

def roleView (n : Nat) (s : DataState) : DataState :=
  let read r := s.regs.get (roundRole n r)
  {s with regs := ⟨read .rax, read .rcx, read .rdx, read .rbx,
    read .rsp, read .rbp, read .rsi, read .rdi, read .r8, read .r9,
    read .r10, read .r11, read .r12, read .r13, read .r14, read .r15⟩}

@[simp] theorem roleView_reg (n : Nat) (s : DataState) (r : GPR) :
    (roleView n s).regs.get r = s.regs.get (roundRole n r) := by cases r <;> rfl

private theorem roleView_write (n : Nat) (s : DataState) (r : GPR) (w : Word) :
    roleView n (putWord s (roundRole n r) w) = putWord (roleView n s) r w := by
  suffices regs : (roleView n (putWord s (roundRole n r) w)).regs =
      (putWord (roleView n s) r w).regs by
    cases s
    simp only [roleView, putWord] at regs ⊢
    rw [regs]
  have reads (q : GPR) :
      (roleView n (putWord s (roundRole n r) w)).regs.get q =
        (putWord (roleView n s) r w).regs.get q := by
    simp only [roleView_reg]
    change (s.regs.set (roundRole n r) w).get (roundRole n q) =
      ((roleView n s).regs.set r w).get q
    by_cases eq : q = r
    · subst q
      simp [Regs.get_set_same]
    · have diff : roundRole n q ≠ roundRole n r := fun h => eq (role_injective n h)
      simp [Regs.get_set_ne, eq, Ne.symm eq, diff, Ne.symm diff]
  generalize (roleView n (putWord s (roundRole n r) w)).regs = left at reads ⊢
  generalize (putWord (roleView n s) r w).regs = right at reads ⊢
  cases left
  cases right
  exact congrArg (fun f : GPR → Word => Regs.mk
    (f .rax) (f .rcx) (f .rdx) (f .rbx) (f .rsp) (f .rbp) (f .rsi) (f .rdi)
    (f .r8) (f .r9) (f .r10) (f .r11) (f .r12) (f .r13) (f .r14) (f .r15))
    (funext reads)

def renameOp (n : Nat) : RoundOp → RoundOp
  | .move d r => .move (roundRole n d) (roundRole n r)
  | .binary op d r => .binary op (roundRole n d) (roundRole n r)
  | .addIndexed d b off => .addIndexed (roundRole n d) (roundRole n b) off
  | .rotate d imm => .rotate (roundRole n d) imm

private theorem renamed_eval (n : Nat) (op : RoundOp) (s : DataState) :
    roleView n ((renameOp n op).eval s) = op.eval (roleView n s) := by
  cases op <;> simp [renameOp, RoundOp.eval, roleView_write]
  case addIndexed d base off =>
    have index := (fixed_roles n).2.2
    simp only [indexedWord, roleView_reg, index]
    rfl

def renameCode (n : Nat) (ops : List (RoundOp × Nat)) :=
  ops.map fun (op, width) => (renameOp n op, width)

private theorem renamed_block (n : Nat) (ops : List (RoundOp × Nat)) (s : DataState) :
    roleView n (evalBlock (renameCode n ops) s) = evalBlock ops (roleView n s) := by
  induction ops generalizing s with
  | nil => rfl
  | cons pair rest ih =>
    obtain ⟨op, width⟩ := pair
    simp only [renameCode, evalBlock, List.map_cons, List.foldl_cons] at ih ⊢
    rw [ih, renamed_eval]

def groupRound (n : Nat) := renameCode n (roundAt (BitVec.ofNat 64 (8 * n)))

def groupImage (n : Nat) := (Crypto.SHA512Blocks.Image.X86_64.drop (51 + 33 * n)).take 33

set_option maxRecDepth 8192 in
theorem groupRound_decodes :
    ∀ n : Fin 8, (groupImage n.val).mapM (fun bytes => decodeAt bytes 0) =
      some (instructions (groupRound n.val)) := by decide +kernel

private theorem roundRole_next (n : Nat) (s : DataState) :
    workingState (roleView (n + 1) s) = rotatedState (workingState (roleView n s)) := by rfl

theorem groupRound_state (n : Fin 8) (s : Cpu) (live : s.ms = none) :
    let before := roleView n.val (project s)
    let out := X86.run (instructions (groupRound n.val)) s
    let disp := BitVec.ofNat 64 (8 * n.val)
    workingState (roleView (n.val + 1) (project out)) =
      round (indexedWord before .rsp disp) (indexedWord before .rcx disp) (workingState before) ∧
      out.ms = none := by
  have forms : ∀ i : Fin 8, (groupRound i.val).all (fun p => p.1.supported) = true := by decide +kernel
  obtain ⟨effect, running⟩ := round_block (groupRound n.val) s live (forms n)
  refine ⟨?_, running⟩
  dsimp only
  rw [roundRole_next, effect]
  unfold groupRound
  rw [renamed_block]
  exact roundAt_state _ _

end Crypto.SHA512Block.X86_64
