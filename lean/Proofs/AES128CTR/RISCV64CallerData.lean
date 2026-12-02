import Proofs.Poly1305.RISCV64CallerFrame
import Proofs.AES128CTR.RISCV64OperandGrants

namespace Crypto.AES128CTR.RISCV64

open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (callerEnter callerLeave reservedStack savedOffset scalar)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots)

private def save (locals : Nat) (slot : FrameSlot) : Op :=
  .core (scalar (.store .double slot.register 2#5 (savedOffset locals slot)) 2)

private def restore (locals : Nat) (slot : FrameSlot) : Op :=
  .core (scalar (.load .double slot.register 2#5 (savedOffset locals slot)) 2)

private theorem save_data (s : CPU) (locals : Nat) (slots : List FrameSlot)
    (grant : ∀ slot ∈ slots, (Access.write (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants (slots.map (save locals)) s := by
  apply DataGrants.of_fixed_operands _ _ [2#5]
  · constructor
    · intro op hit a found
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · intro op hit r member
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      rintro h
      cases h
  · intro op hit a found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
    obtain rfl := Option.some.inj found
    exact grant slot here

private theorem restore_data (s : CPU) (locals : Nat) (slots : List FrameSlot)
    (keep : ∀ slot ∈ slots, slot.register ≠ 2#5)
    (grant : ∀ slot ∈ slots, (Access.read (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants (slots.map (restore locals)) s := by
  apply DataGrants.of_fixed_operands _ _ [2#5]
  · constructor
    · intro op hit a found
      obtain ⟨slot, _, rfl⟩ := List.mem_map.mp hit
      obtain rfl := Option.some.inj found
      exact List.mem_cons_self
    · intro op hit r member
      obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
      obtain rfl := List.mem_singleton.mp member
      exact fun eq => keep slot here (Option.some.inj eq)
  · intro op hit a found
    obtain ⟨slot, here, rfl⟩ := List.mem_map.mp hit
    obtain rfl := Option.some.inj found
    exact grant slot here

theorem caller_enter_data (s : CPU) (locals : Nat)
    (grant : ∀ slot ∈ frameSlots, (Access.write (reservedStack s locals + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants ((callerEnter locals).map Op.core) s := by
  let reserve : Op := .core (scalar (.addi 2#5 2#5 (-BitVec.ofNat 64 (locals + 112))) 2)
  let ready := reserve.step s
  have stack : ready.reg 2#5 = reservedStack s locals := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-BitVec.ofNat 64 (locals + 112)))).reg 2#5 = _
    simp (config := {decide := true}) [Crypto.RISCV64.reg_put, reservedStack, BitVec.sub_eq_add_neg]
  change DataGrants (reserve :: frameSlots.map (save locals)) s
  refine ⟨rfl, save_data ready locals frameSlots ?_⟩
  intro slot inFrame
  rw [stack]
  exact grant slot inFrame

theorem caller_leave_data (s : CPU) (locals : Nat)
    (grant : ∀ slot ∈ frameSlots, (Access.read (s.reg 2#5 + savedOffset locals slot) .double).permitted s.mem = true) :
    DataGrants ((callerLeave locals).map Op.core) s := by
  have split : (callerLeave locals).map Op.core = (frameSlots.map (restore locals)) ++
      [.core (scalar (.addi 2#5 2#5 (BitVec.ofNat 64 (locals + 112))) 2), .core (scalar .ret 2)] := by
    simp only [callerLeave, List.map_append, List.map_map, Function.comp_def, List.map_cons, List.map_nil]
    rfl
  have kept : frameSlots.all (fun slot => decide (slot.register ≠ 2#5)) = true := by decide +kernel
  rw [split, data_grants_append]
  exact ⟨restore_data s locals frameSlots (fun slot h => of_decide_eq_true (List.all_eq_true.mp kept slot h)) grant,
    ⟨rfl, rfl, True.intro⟩⟩

end Crypto.AES128CTR.RISCV64
