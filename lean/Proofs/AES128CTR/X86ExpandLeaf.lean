import Proofs.AES128CTR.X86ExpandBody

namespace Crypto.AES128CTR.X86_64

open X86
open Crypto.Reference (AES128Key aes128Expand)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerStack caller_leave_execution)
open Crypto.HMACSHA256.X86_64 (returnCode pushedMemory savedBase savedOffset frame_saved_memory frame_saved_word
  restored_register restored_live restored_stack_and_link restored_status)
open Crypto.X86_64 (savedReg)
open Crypto.ARM64.Imported (region_store_delta address_delta)

def executeExpand (s : Cpu) : Cpu := execute (returnCode 248#64 7) (executeExpandBody s)

structure ExpandLeafAccess (base : Val) (s : Cpu) : Prop where
  work : ExpandBodyAccess base s
  savedOutsideOutput : ∀ (i : Fin 7) (j : Fin 8),
    704 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - s.regs.get .rsi).toNat

private theorem expand_saved_base (s : Cpu) : savedBase s = expandStack s + 248#64 := by
  unfold expandStack callerStack
  rw [BitVec.sub_add_cancel]
  rfl

private theorem saved_base_from_floor (s : Cpu) : savedBase s = (expandStack s - 360#64) + BitVec.ofNat 64 608 := by
  rw [expand_saved_base]
  simp [BitVec.sub_eq_add_neg, BitVec.add_assoc]

private theorem expand_save_outside_work (s : Cpu) (i : Fin 7) (j : Fin 8) :
    600 ≤ (savedBase s + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - (expandStack s - 360#64)).toNat := by
  rw [saved_base_from_floor, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add,
    address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  · omega
  · have := i.isLt; have := j.isLt; omega

attribute [local irreducible] execute executeExpandBody

set_option maxRecDepth 8192 in
theorem expand_leaf_effect_with_status (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none)
    (pc : s.rip = expandPC base 0) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : ExpandLeafAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    let out := executeExpand s
    out.regs.get .rax = 0#64 ∧
    (∀ r : Fin 11, encryptReadPlanes out (expandOutputSlot s r) = schedulePlanes key r) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, 704 ≤ (p - s.regs.get .rsi).toNat → 656 ≤ (p - (expandStack s - 360#64)).toNat → out.mem.read p = s.mem.read p) := by
  have body := expand_body_effect base s key live pc access.work encoded
  dsimp only [executeExpand]
  generalize workShape : executeExpandBody s = ready at body ⊢
  have restore_word (i : Fin 7) :
      ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (8 * i.val)) := by
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    exact body.outside _ ⟨access.savedOutsideOutput i ⟨j, fits⟩, expand_save_outside_work s i ⟨j, fits⟩⟩
  have linkAddress : savedBase s + 48#64 = s.regs.get .rsp := BitVec.sub_add_cancel _ _
  have link : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [← linkAddress]
    have stable : ready.mem.readSize .q (savedBase s + 48#64) = (pushedMemory s 6).readSize .q (savedBase s + 48#64) :=
      restore_word 6
    rw [stable]
    apply Mem.readN_congr _ _ _ 8
    intro j fits
    apply encrypt4_pushes_outside
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add, address_delta,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 48 + j < 2 ^ 64)]
    omega
  have cursor : ready.regs.get .rsp + 248#64 + 48#64 = s.regs.get .rsp := by
    rw [show ready.regs.get .rsp = _ from body.stack, ← expand_saved_base, linkAddress]
  have good : canonical (ready.mem.readSize .q (ready.regs.get .rsp + 248#64 + 48#64)) = true := by
    rwa [cursor, link]
  have result := caller_leave_execution ready 248#64 7 body.live good
  obtain ⟨stack, target, memory⟩ := restored_stack_and_link ready 248#64 7
  rw [result]
  refine ⟨(restored_status ready 248#64 7).trans body.status, ?_, ?_, ?_, (restored_live ready 248#64 7).trans body.live, ?_, ?_⟩
  · intro r
    unfold encryptReadPlanes
    rw [memory]
    exact body.values r
  · rw [stack, show 56#64 = 48#64 + 8#64 from rfl, ← BitVec.add_assoc, cursor]
  · rw [target, cursor, link]
  · intro i
    rw [restored_register, show ready.regs.get .rsp = _ from body.stack, ← expand_saved_base]
    let slot : Fin 7 := ⟨5 - i.val, by omega⟩
    have value := restore_word slot
    change ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (pushedMemory s 6).readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) at value
    change ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) = _
    rw [value, ← frame_saved_memory .entry s, frame_saved_word]
  · intro p schedule stack
    have outsideSaved : 48 ≤ (p - savedBase s).toNat := by
      rw [saved_base_from_floor]
      exact region_store_delta _ _ _ _ _ (by decide) stack
    rw [memory]
    exact (body.outside p ⟨schedule, Nat.le_trans (by decide) stack⟩).trans
      (encrypt4_pushes_outside s p outsideSaved)

theorem expand_leaf_effect (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none)
    (pc : s.rip = expandPC base 0) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : ExpandLeafAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec) :
    let out := executeExpand s
    (∀ r : Fin 11, encryptReadPlanes out (expandOutputSlot s r) = schedulePlanes key r) ∧
    out.regs.get .rsp = s.regs.get .rsp + 8#64 ∧ out.rip = s.mem.readSize .q (s.regs.get .rsp) ∧ out.ms = none ∧
    (∀ i : Fin 6, out.regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
    (∀ p, 704 ≤ (p - s.regs.get .rsi).toNat → 656 ≤ (p - (expandStack s - 360#64)).toNat → out.mem.read p = s.mem.read p) :=
  (expand_leaf_effect_with_status base s key live pc ret access encoded).2

theorem expand_leaf_ref (base : Val) (s : Cpu) (key : AES128Key) (live : s.ms = none)
    (pc : s.rip = expandPC base 0) (ret : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (access : ExpandLeafAccess base s)
    (encoded : ∀ i : Fin 16, s.mem.read (s.regs.get .rdi + BitVec.ofNat 64 i.val) = key[i].toBitVec)
    (r : Fin 11) (b : Fin 4) :
    blockInPlanes (encryptReadPlanes (executeExpand s) (expandOutputSlot s r)) b =
      EthLib.Cryptography.Aes.roundKey (Nr := 10) (aes128Expand key) r.val (by omega) := by
  rw [(expand_leaf_effect base s key live pc ret access encoded).1 r]
  exact schedulePlanes_block key r b

end Crypto.AES128CTR.X86_64
