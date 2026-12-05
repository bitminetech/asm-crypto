import Proofs.BlsFpFromBytes64.X86Code
import Proofs.KzgFrFromDigest.X86Entry

namespace Crypto.BlsFpFromBytes64.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.Kzg.FrFromDigest.X86_64 (stagedWord word_effect)

def stagedLimb (s : Cpu) (index : Nat) : Cpu :=
  let source := 56 - 8 * index
  stagedWord s source (8 * index) (if source = 0 then 3 else 4) (if index = 0 then 4 else 5)

theorem load_limb_effect (s : Cpu) (index : Nat) (live : s.ms = none) :
    execute (loadLimb index) s = stagedLimb s index := by
  exact word_effect _ _ _ _ _ live

theorem staged_limb_live (s : Cpu) (index : Nat) : (stagedLimb s index).ms = s.ms := rfl

theorem staged_limb_stack (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rsp = s.regs.get .rsp := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp)]

theorem staged_limb_source (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rsi = s.regs.get .rsi := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsi)]

theorem staged_limb_destination (s : Cpu) (index : Nat) :
    (stagedLimb s index).regs.get .rbx = s.regs.get .rbx := by
  simp [stagedLimb, stagedWord, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rbx)]

theorem staged_limbs_effect (s : Cpu) (indices : List Nat) (live : s.ms = none) :
    execute (indices.flatMap loadLimb) s = indices.foldl stagedLimb s := by
  induction indices generalizing s with
  | nil => rfl
  | cons i tail ih =>
    rw [List.flatMap_cons, execute_append, load_limb_effect _ _ live]
    exact ih _ ((staged_limb_live s i).trans live)

end Crypto.BlsFpFromBytes64.X86_64
