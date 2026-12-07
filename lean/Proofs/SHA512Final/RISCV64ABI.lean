import Proofs.SHA512Final.RISCV64Frame
import Proofs.SHA512OneShot.RISCV64CallABI

namespace Crypto.SHA512Final.RISCV64

open Crypto.RISCV64 (Addr CPU)
open Crypto.Poly1305.RISCV64 (savedBase caller_enter_saved)
open Crypto.SHA512OneShot.RISCV64 (CallABIResult restoreCall_abi)
open Crypto.SHA512Block.RISCV64 (wordOffset seedFinalizeEntered)
open Crypto.SHA512Blocks.RISCV64.Caller (emitted emitFinal lastReturned)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (frameSlot ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Baseline (BorrowScope)
open Crypto.Reference.SHA512Final (Input)

private theorem saved_address (s : CPU) : savedBase s = s.reg 2#5 - 112#64 := rfl

private theorem saved_slots_numeric (sp : Addr) (i : Fin 13) (j : Fin 8) :
    let p := sp - 112#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    752 ≤ (p - (sp - 864#64)).toNat ∧ 8 ≤ (p - (sp - 112#64 + 104#64)).toNat := by
  have cancel (a b c : Addr) : a + b - (a + c) = b - c := by bv_omega
  simp only [wordOffset, BitVec.sub_eq_add_neg sp, BitVec.add_assoc, cancel]
  revert i j
  decide +kernel

private theorem saved_slots_in_stack {base s input} (entry : DigestEntry base s input) (i : Fin 13) (j : Fin 8) :
    (stackRegion s).Contains (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  have offset (sp : Addr) : sp - 112#64 = sp - 864#64 + 752#64 := by bv_omega
  rw [saved_address, offset, wordOffset, BitVec.add_assoc, BitVec.add_assoc,
    ← show BitVec.ofNat 64 752 = 752#64 from rfl, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ entry.stackValid _ (by change 752 + (8 * i.val + j.val) < 864; omega)

private theorem saved_gaps {base s input} (entry : DigestEntry base s input) (i : Fin 13) (j : Fin 8) :
    BodyGap s (savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val) := by
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have stack := saved_slots_in_stack entry i j
  have away : ¬(context s).Contains p := fun h => entry.stateStack p ⟨h, stack⟩
  have context := caller_outside_delta (context s) entry.contextValid p away
  have transfer (d : Nat) (fit : d ≤ 200) : 200 - d ≤ (p - (s.reg 10#5 + BitVec.ofNat 64 d)).toNat := by
    apply Crypto.SHA512OneShot.frameOffset p (s.reg 10#5) d 200 (200 - d) (by omega) _ context
    omega
  exact ⟨(saved_slots_numeric (s.reg 2#5) i j).1, (saved_slots_numeric (s.reg 2#5) i j).2,
    (by decide : 64 ≤ 200).trans context, transfer 72 (by decide),
    caller_outside_delta (digest s) entry.digestValid p (fun h => entry.digestStack p ⟨h, stack⟩)⟩

private theorem word_saved (old new : Arm64.Memory) (location value : Addr)
    (same : ∀ j : Fin 8, new.cells (location + BitVec.ofNat 64 j.val) = old.cells (location + BitVec.ofNat 64 j.val))
    (initial : old.read64 location = value) : new.read64 location = value :=
  (read64_eq_of_cells location same).trans initial

set_option maxRecDepth 16384 in
theorem restored_word {base s input} (entry : DigestEntry base s input)
    (scope : BorrowScope) (permissions : ScopedPermissions scope s.mem) (i : Fin 13) :
    (emitFinal (lastReturned (lengthReady s input))).mem.read64 (savedBase s + wordOffset i.val) =
      s.reg (frameSlot i.val).register :=
  word_saved (seedFinalizeEntered s).mem (emitFinal (lastReturned (lengthReady s input))).mem (savedBase s + wordOffset i.val)
    (s.reg (frameSlot i.val).register)
    (fun j => body_keeps_saved entry scope permissions _ (saved_gaps entry i j))
    (caller_enter_saved s 0 i)

set_option maxRecDepth 16384 in
theorem final_abi {base s input} (entry : DigestEntry base s input) (scope : BorrowScope)
    (permissions : ScopedPermissions scope s.mem) (link : (s.reg 1#5).toNat % 2 = 0) :
    CallABIResult s (done s input) :=
  restoreCall_abi s (emitted (lengthReady s input))
    ((emitted_geometry entry scope permissions).2.trans (saved_address s).symm)
    (restored_word entry scope permissions) link

end Crypto.SHA512Final.RISCV64
