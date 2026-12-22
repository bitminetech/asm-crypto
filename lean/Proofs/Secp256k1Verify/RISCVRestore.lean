import Proofs.Secp256k1PointMul.RISCVNative
import Proofs.Secp256k1Verify.Spills
import Proofs.Secp256k1Verify.RISCVFrameGrants

namespace Crypto.Secp256k1.Verify.RISCV64
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.Linked (Replay fragment_replay Loaded)
open Crypto.Poly1305.RISCV64 (CodeGrants caller_return_stack caller_return_slot caller_return_pc caller_return_memory
  savedOffset frameSlotAddress)
open Crypto.X25519.Invert.RISCV64 (observations observations_append DataGrants)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_canRead)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted)

set_option maxRecDepth 24000
set_option maxHeartbeats 3400000

structure Restored (s u t : CPU) : Prop where
  status : t.reg 10 = u.reg 10
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  memory : t.mem = u.mem

attribute [local irreducible] runOps observations

theorem restore_result {base dst : Addr} {s u : CPU} (c : Initial base s)
    (stack : u.reg 2 = s.reg 2 - 944#64)
    (kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) dst 104) :
    Restored s u (runOps restoreCode u) := by
  have atSaved (i : Fin 13) :
      u.mem.read64 (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    rw [kept.read _ (by have := i.isLt; omega), framed, (save_effect s).2.2]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have address : u.reg 2 + 832#64 = s.reg 2 - 112#64 := by rw [stack]; bv_omega
  constructor
  · rw [restore_status]
  · rw [restore_effect, caller_return_pc]
    have link : u.mem.read64 (s.reg 2 - 112#64) = s.reg 1 := by
      have z := atSaved 0
      change u.mem.read64 (s.reg 2 - 112#64 + 0#64) = s.reg 1 at z
      rwa [BitVec.add_zero] at z
    change u.mem.read64 (u.reg 2 + 832#64) &&& ~~~(1#64) = _
    rw [address, link, c.link]
  · rw [restore_effect, caller_return_stack]
    change u.reg 2 + 944#64 = _
    rw [stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    rw [restore_effect, caller_return_slot _ _ _ (inside i), frameSlotAddress, savedOffset,
      frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc]
    change u.mem.read64 (u.reg 2 + 832#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address, atSaved]
  · rw [restore_effect,caller_return_memory]

theorem closing_grants {base dst : Addr} {s u : CPU} (c : Initial base s)
    (stack : u.reg 2 = s.reg 2 - 944#64) (align : (frame s).base.toNat % 8 = 0)
    (kept : Spills (framed s).mem u.mem (s.reg 2 - 112#64) dst 104) :
    DataGrants restoreCode u := by
  apply restore_grants
  intro slot inside
  have bounds : ∀ i ∈ frameSlots, i.index < 13 := by decide +kernel
  have bound := bounds slot inside
  have sp : u.reg 2#5 = (frame s).base := stack
  have saved : (frame s).base + 832#64 = s.reg 2 - 112#64 := by
    change s.reg 2 - 944#64 + 832#64 = _
    bv_omega
  have grant := read64_granted s.mem (frame s) c.frameRead align (832 + 8 * slot.index)
    (by omega) (by change 832 + 8 * slot.index + 8 ≤ 944; omega)
  unfold frameSlotAddress savedOffset
  rw [sp]
  simp only [BitVec.ofNat_add,← BitVec.add_assoc,saved,
    Access.permitted,Bool.and_eq_true] at grant ⊢
  refine ⟨grant.1,?_⟩
  change u.mem.canRead (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * slot.index)) 8 = true
  rw [kept.readable _ (by omega),framed,(save_effect s).2.2]
  exact writeWords_canRead _ _ _ _ _ _ grant.2
end Crypto.Secp256k1.Verify.RISCV64
