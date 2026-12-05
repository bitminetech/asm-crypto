import Proofs.BlsFpPow.X86PublicBasics

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)

private theorem child_arg (base : Val) (site : Site) (s : Cpu) (r : GPR) (other : r ≠ .rsp) :
    (entryState base site s).regs.get r = s.regs.get r := by
  simp [entryState, Regs.get_set_ne, Ne.symm other]

theorem product_public {base : Val} {a b : Invocation base} (site : Site) {s t : Cpu} {d x y : Slot}
    (same : SamePublic a b)
    (left : ProductOperands a site s d x y) (right : ProductOperands b site t d x y)
    (pcS : s.rip = callAddress base site) (pcT : t.rip = callAddress base site)
    (inputsS : Crypto.BlsFpMul.X86_64.Inputs (entryState base site s) (calleeBase base))
    (inputsT : Crypto.BlsFpMul.X86_64.Inputs (entryState base site t) (calleeBase base)) :
    productEvents base site s = productEvents base site t := by
  have stack := left.stack.trans (same.local_stack.trans right.stack.symm)
  have enterStack :
      (entryState base site s).regs.get .rsp = (entryState base site t).regs.get .rsp := by
    rw [(call_restores_address site base s).2, (call_restores_address site base t).2, innerStack, innerStack, stack]
  have child : Crypto.BlsFpMul.X86_64.PublicPointers (entryState base site s) (entryState base site t) := by
    refine ⟨enterStack, ?_, ?_, ?_⟩
    · rw [child_arg _ _ _ _ (by decide), child_arg _ _ _ _ (by decide), left.output, right.output, same.slot]
    · rw [child_arg _ _ _ _ (by decide), child_arg _ _ _ _ (by decide), left.left, right.left, same.slot]
    · rw [child_arg _ _ _ _ (by decide), child_arg _ _ _ _ (by decide), left.right, right.right, same.slot]
  have callSeen : callEvents site s = callEvents site t := by
    unfold callEvents innerStack
    rw [pcS, pcT, stack]
  rw [productEvents, productEvents, callSeen, Crypto.BlsFpMul.X86_64.public_trace inputsS inputsT child]

private theorem product_observation_count (code : List Instr) (s : Cpu) :
    (Crypto.BlsFpMul.X86_64.observe code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons op tail ih =>
    simp only [Crypto.BlsFpMul.X86_64.observe, List.length_cons, ih]

theorem product_count (base : Val) (site : Site) (s : Cpu) :
    (productEvents base site s).length = Crypto.BlsFpMul.X86_64.code.length + 1 := by
  simp only [productEvents, List.cons_append, List.nil_append, List.length_cons, product_observation_count]

end Crypto.BlsFpPow.X86_64
