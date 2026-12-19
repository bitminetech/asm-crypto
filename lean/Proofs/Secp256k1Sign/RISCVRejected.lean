import Proofs.Secp256k1Sign.RISCVEntry

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.X25519.Invert.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (caller_return_stack caller_return_slot caller_return_pc caller_return_memory
  savedOffset frameSlotAddress)
open Crypto.HMACSHA256.RISCV64 (frameSlots frameSlot frameSlot_index)
open Crypto.HMACSHA256.ARM64 (writeWords_word)
open Crypto.Secp256k1.PublicKey (valid)

set_option maxRecDepth 17000
set_option maxHeartbeats 1800000

structure Rejected (s t : CPU) : Prop where
  status : t.reg 10 = 4#64
  pc : t.pc = s.reg 1
  stack : t.reg 2#5 = s.reg 2#5
  saved : ∀ i : Fin 13, t.reg (frameSlot i.val).register = s.reg (frameSlot i.val).register
  outside : ∀ p, ¬(frame s).Contains p → t.mem.cells p = s.mem.cells p

attribute [local irreducible] execute tested

private theorem close_frame {base : Addr} {s u : CPU} (c : Initial base s)
    (g : Decision base s u) : Rejected s (execute restoreCode u) := by
  have atSaved (i : Fin 13) :
      u.mem.read64 (s.reg 2 - 112#64 + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    rw [g.memory, framed, (save_effect s).2.2]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have address : u.reg 2 + 1008#64 = s.reg 2 - 112#64 := by rw [g.stack]; bv_omega
  constructor
  · rw [restore_status, g.status]
  · rw [restore_effect, caller_return_pc]
    have link : u.mem.read64 (s.reg 2 - 112#64) = s.reg 1 := by
      have z := atSaved 0
      change u.mem.read64 (s.reg 2 - 112#64 + 0#64) = s.reg 1 at z
      rwa [BitVec.add_zero] at z
    change u.mem.read64 (u.reg 2 + 1008#64) &&& ~~~(1#64) = _
    rw [address, link, c.link]
  · rw [restore_effect, caller_return_stack]
    change u.reg 2 + 1120#64 = _
    rw [g.stack]
    exact BitVec.sub_add_cancel _ _
  · intro i
    have inside : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots := by decide +kernel
    rw [restore_effect, caller_return_slot _ _ _ (inside i), frameSlotAddress, savedOffset,
      frameSlot_index i, BitVec.ofNat_add, ← BitVec.add_assoc]
    change u.mem.read64 (u.reg 2 + 1008#64 + BitVec.ofNat 64 (8 * i.val)) = _
    rw [address, atSaved]
  · intro p away
    rw [restore_effect, caller_return_memory, g.memory]
    exact framed_outside c p away

theorem rejected_returns {base : Addr} {s : CPU} (c : Initial base s)
    (bad : valid (inputValue s) = false) :
    (tested s).pc = base + 3100#64 ∧ Rejected s (rejected s) := by
  have g := decision c
  refine ⟨?_, close_frame c g⟩
  rw [g.pc, bad]
  rfl

end Crypto.Secp256k1.Sign.RISCV64
