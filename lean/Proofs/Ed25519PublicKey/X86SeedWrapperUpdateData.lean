import Proofs.Ed25519PublicKey.X86SeedWrapperUpdateEntry
import Proofs.SHA512Block.X86SeedUpdateControl

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.ARM64.Imported (address_delta)
open Crypto.Poly1305.X86_64 (caller_enter_execution entered_caller_state enteredCaller)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_memory frame_saved_outside savedBase)

theorem updateSave_read {s : Cpu} (live : s.ms = none) (p : Val)
    (away : 48 ≤ (p - savedBase s).toNat) :
    (updateSaved s).mem.read p = s.mem.read p := by
  have effect : updateSaved s = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 live
  rw [effect, (entered_caller_state s 8#64 4).2.2.2, ← frame_saved_memory .entry s]
  exact frame_saved_outside .entry s p away

theorem updateSave_regs {s : Cpu} (live : s.ms = none) :
    (updateSaved s).regs.get .rdi = s.regs.get .rdi ∧
      (updateSaved s).regs.get .rsi = s.regs.get .rsi := by
  have effect : updateSaved s = enteredCaller s 8#64 4 := caller_enter_execution s 8#64 4 live
  rw [effect, (entered_caller_state s 8#64 4).2.2.1]
  exact ⟨Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_ne _ _ _ _ (by decide)⟩

set_option maxRecDepth 8192 in
private theorem wrapperCountGap (s : Cpu) (base : Val) (view : WrapperUpdateEntryView base s)
    (j : Nat) (hj : j < 8) :
    48 ≤ ((wrapperUpdateEntry s).regs.get .rdi + 64#64 + BitVec.ofNat 64 j -
      savedBase (wrapperUpdateEntry s)).toNat := by
  rw [view.ctx, savedBase, view.stack]
  have addr : s.regs.get .rsp - 264#64 + 64#64 + BitVec.ofNat 64 j =
      (s.regs.get .rsp - 272#64 - 48#64) + (120#64 + BitVec.ofNat 64 j) := by
    let sp := s.regs.get .rsp
    change sp - 264#64 + 64#64 + BitVec.ofNat 64 j =
      (sp - 272#64 - 48#64) + (120#64 + BitVec.ofNat 64 j)
    have a : (-264#64 : Val) + 64#64 = -200#64 := rfl
    have b : (-272#64 : Val) + -48#64 + 120#64 = -200#64 := rfl
    simp only [BitVec.sub_eq_add_neg, ← BitVec.add_assoc]
    have shift : sp + -272#64 + -48#64 + 120#64 = sp + -200#64 := by
      rw [BitVec.add_assoc sp, BitVec.add_assoc sp, b]
    have start : sp + -264#64 + 64#64 = sp + -200#64 := by rw [BitVec.add_assoc sp, a]
    rw [shift, start]
  rw [addr, address_delta, ← show BitVec.ofNat 64 120 = 120#64 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 120 + j < 2 ^ 64)]
  omega

set_option maxRecDepth 8192 in
theorem seedWrapper_updateSavedCount {s : Cpu} {base : Val} (view : WrapperUpdateEntryView base s) :
    updateCountWord (updateSaved (wrapperUpdateEntry s)) = 0#64 := by
  let entry := wrapperUpdateEntry s
  have regs := updateSave_regs view.live
  have count : updateCountWord (updateSaved entry) = updateCountWord entry := by
    unfold updateCountWord
    rw [regs.1]
    apply Mem.readN_congr
    intro j hj
    exact updateSave_read view.live _ (wrapperCountGap s base view j hj)
  exact count.trans view.count

end Crypto.Ed25519.PublicKey.X86_64
