import Proofs.X25519.RISCV64SailCall

namespace Crypto.X25519.Ladder.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (Op)

def called (i : Fin 24) (s : CPU) : CPU :=
  (callOp i).step (prepared (argumentsAt i) s)

theorem prefix_width (i : Fin 24) :
    prepareOffset i + 2 * (prepare (argumentsAt i)).length = callOffset i := by
  have checked : ∀ i : Fin 24,
      prepareOffset i + 2 * (prepare (argumentsAt i)).length = callOffset i := by decide +kernel
  exact checked i

theorem called_regs (i : Fin 24) (s : CPU) (j : BitVec 5) (outside : j ≠ 1) :
    (called i s).reg j = (prepared (argumentsAt i) s).reg j := by
  let front := prepared (argumentsAt i) s
  change (front.put 1 (front.pc + 4)).reg j = front.reg j
  rw [Crypto.RISCV64.reg_put, if_neg outside]
  split
  · next zero => subst j; rfl
  · rfl

structure CallEffect (base : Addr) (i : Fin 24) (s : CPU) : Prop where
  arguments : ∀ index slot, (argumentsAt i).localSlots[index]? = some slot →
    (called i s).reg (BitVec.ofNat 5 (10 + index)) = s.reg 2 + BitVec.ofNat 64 slot.offset
  mask : (argumentsAt i).swapMask = true → (called i s).reg 12 = s.reg 9
  stack : (called i s).reg 2 = s.reg 2
  memory : (called i s).mem = s.mem
  target : (called i s).pc = base + BitVec.ofNat 64 (routineOffset (argumentsAt i).routine)
  link : (called i s).reg 1 = base + BitVec.ofNat 64 (callOffset i) + 4

theorem call_effect (base : Addr) (i : Fin 24) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (prepareOffset i)) : CallEffect base i s := by
  obtain ⟨arguments, mask, stack, memory, atCall⟩ := site_argument_effect i s
  have cursor : (prepared (argumentsAt i) s).pc = base + BitVec.ofNat 64 (callOffset i) := by
    rw [atCall, pc, BitVec.add_assoc, ← BitVec.ofNat_add, prefix_width]
  obtain ⟨target, link, same⟩ := call_transfer _ base i cursor
  refine ⟨?_, ?_, ?_, same.trans memory, target, link.trans (congrArg (· + 4) cursor)⟩
  · intro index slot present
    have finite : index < 3 := by
      have length : ∀ j : Fin 24, (argumentsAt j).localSlots.length ≤ 3 := by decide +kernel
      have inside : index < (argumentsAt i).localSlots.length := by
        by_contra! tooHigh
        rw [List.getElem?_eq_none tooHigh] at present
        contradiction
      exact Nat.lt_of_lt_of_le inside (length i)
    have distinct : BitVec.ofNat 5 (10 + index) ≠ 1 := by
      intro equal
      have values := congrArg BitVec.toNat equal
      simp only [BitVec.toNat_ofNat, Nat.reducePow] at values
      rw [Nat.mod_eq_of_lt (by omega)] at values
      change 10 + index = 1 at values
      omega
    exact (called_regs i s _ distinct).trans (arguments index slot present)
  · intro enabled
    exact (called_regs i s _ (by decide)).trans (mask enabled)
  · exact (called_regs i s _ (by decide)).trans stack

end Crypto.X25519.Ladder.RISCV64
