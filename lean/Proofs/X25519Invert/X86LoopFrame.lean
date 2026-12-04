import Proofs.X25519Invert.X86Value

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)

def OutsideLoop (sp p : Val) : Prop :=
  64 ≤ (p - (sp - 80#64)).toNat ∧ 8 ≤ (p - (sp - 8#64)).toNat ∧ 32 ≤ (p - (sp + 32#64)).toNat

attribute [local irreducible] runRound afterSquare CallSite.product

theorem RoundExit.keeps_cell {base : Val} {a : Authority} {s : Cpu} {i : Fin 255}
    (checked : RoundExit base a s i) (p : Val) (outside : OutsideLoop (s.regs.get .rsp) p) :
    (byteView (runRound s i).mem).cells p = (byteView s.mem).cells p := by
  have square := CallSite.square.product_frame s checked.squareArgs checked.squareSerial p
    outside.1 outside.2.1 outside.2.2
  have tabled : (byteView (afterSquare s).mem).cells p = (byteView s.mem).cells p := by
    rw [checked.tableMemory]
    exact square
  have stack : (afterSquare s).regs.get .rsp = s.regs.get .rsp := by
    rw [checked.tableStack, checked.squareSerial.stack, checked.squareArgs.stack, BitVec.sub_add_cancel]
  rw [checked.latchMemory]
  cases bit : exponent.testBit i.val with
  | false => simpa only [afterProducts, bit, Bool.false_eq_true, if_false] using tabled
  | true =>
    obtain ⟨args, serial⟩ := checked.optionalProduct bit
    have held : OutsideLoop ((afterSquare s).regs.get .rsp) p := by rwa [stack]
    have product := CallSite.multiply.product_frame (afterSquare s) args serial p held.1 held.2.1 held.2.2
    simp only [afterProducts, bit, if_true]
    exact product.trans tabled

private theorem next_stack_grants {a : Authority} {s out : Cpu} (grants : StackGrants a s)
    (stack : out.regs.get .rsp = s.regs.get .rsp) : StackGrants a out := by
  cases grants
  constructor <;> rw [stack] <;> assumption

theorem loop_keeps_cell {base : Val} {a : Authority} (s : Cpu) (n : Nat) (fits : n < 255)
    (pc : s.rip = base + 0x5d#64) (index : s.regs.get .r12 = BitVec.ofNat 64 n) (live : s.ms = none)
    (code : CodeState base s) (rights : CodeRights base a) (tr : TableRights base a) (grants : StackGrants a s)
    (p : Val) (outside : OutsideLoop (s.regs.get .rsp) p) :
    (byteView (runLoop n fits s).mem).cells p = (byteView s.mem).cells p := by
  induction n generalizing s with
  | zero => exact (round_replay s ⟨0, fits⟩ pc index live code rights tr grants).keeps_cell p outside
  | succ n ih =>
    let i : Fin 255 := ⟨n + 1, fits⟩
    have round := round_replay s i pc index live code rights tr grants
    have counter : (runRound s i).regs.get .r12 = BitVec.ofNat 64 n := by
      rw [round.index]
      change BitVec.ofNat 64 (n + 1) - 1#64 = _
      rw [BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have path := round.path
    have inside : OutsideLoop ((runRound s i).regs.get .rsp) p := by rwa [round.stack]
    exact (ih _ (by omega) (by simpa [i] using round.pc) counter round.live
      (path.keeps_images code rights tr) (next_stack_grants grants round.stack) inside).trans
      (round.keeps_cell p outside)

end Crypto.X25519.Invert.X86_64
