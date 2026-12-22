import Proofs.Secp256k1Sign.RISCVPair
import Proofs.Secp256k1ECDH.RISCVEntryGrants

namespace Crypto.Secp256k1.Sign.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.Linked (Images Loaded Replay checkFragment fragment_replay)
open Crypto.X25519.Invert.RISCV64 (Op execute scalar DataGrants dataGrants_append observations)
open Crypto.HMACSHA256.RISCV64 (frameSlots FrameSlot frameSlot)
open Crypto.Poly1305.RISCV64 (savedOffset frameSlotAddress frame_slot_registers)
open Crypto.Secp256k1.PointAdd.RISCV64 (read64_granted write64_granted)
open Crypto.Secp256k1.PublicKey (valid)

set_option maxRecDepth 60000
set_option maxHeartbeats 42000000

def program (base : Addr) : Images Unit where
  bytes _ := SignImage.RISCV64.instructions
  address _ := base
  decoder _ := ECDH.RISCV64.decodeChunk

theorem prefix_checked (base : Addr) : checkFragment (program base) () 0 prefixCode = true := by
  change checkFragment (program 0) () 0 prefixCode = true
  decide +kernel

theorem closing_checked (base : Addr) : checkFragment (program base) () 3100 restoreCode = true := by
  change checkFragment (program 0) () 3100 restoreCode = true
  decide +kernel

set_option maxHeartbeats 2200000

private def store (slot : FrameSlot) : Op :=
  scalar (.store .double slot.register 2 (savedOffset 1008 slot)) 4

private def reload (slot : FrameSlot) : Op :=
  scalar (.load .double slot.register 2 (savedOffset 1008 slot)) 4

private theorem spill_grants (s : CPU) (slots : List FrameSlot)
    (allowed : ∀ slot ∈ slots, (Access.write (frameSlotAddress 1008 s slot) .double).permitted s.mem = true) :
    DataGrants (slots.map store) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let t := (store slot).step s
    refine ⟨?_, ih t ?_⟩
    · change ((Access.write (frameSlotAddress 1008 s slot) .double).permitted s.mem && true) = true
      rw [allowed slot List.mem_cons_self]; rfl
    · intro next inside
      have previous := allowed next (List.mem_cons_of_mem _ inside)
      change (Access.write (frameSlotAddress 1008 s next) .double).permitted
        (s.mem.write64 (frameSlotAddress 1008 s slot) (s.reg slot.register)) = true
      simpa only [Access.permitted, Crypto.ARM64.Imported.canWrite_write64] using previous

private theorem reload_grants (s : CPU) (slots : List FrameSlot)
    (members : ∀ slot ∈ slots, slot ∈ frameSlots)
    (allowed : ∀ slot ∈ slots, (Access.read (frameSlotAddress 1008 s slot) .double).permitted s.mem = true) :
    DataGrants (slots.map reload) s := by
  induction slots generalizing s with
  | nil => trivial
  | cons slot rest ih =>
    let t := (reload slot).step s
    have away : slot.register ≠ 2#5 := (frame_slot_registers slot (members slot List.mem_cons_self)).2
    have sp : t.reg 2#5 = s.reg 2#5 := by
      change ((s.advance 4).put slot.register (s.mem.read64 (frameSlotAddress 1008 s slot))).reg 2#5 = _
      simp [Crypto.RISCV64.reg_put, Ne.symm away]
    refine ⟨?_, ih t (fun i h => members i (List.mem_cons_of_mem _ h)) ?_⟩
    · change ((Access.read (frameSlotAddress 1008 s slot) .double).permitted s.mem && true) = true
      rw [allowed slot List.mem_cons_self]; rfl
    · intro next inside
      unfold frameSlotAddress
      rw [sp]
      exact allowed next (List.mem_cons_of_mem _ inside)

theorem save_grants (s : CPU) (aligned : (frame s).base.toNat % 8 = 0)
    (w : Crypto.P256.PointLoad.ARM64.Writable s.mem (frame s)) : DataGrants saveCode s := by
  let alloc := scalar (.addi 2 2 (-1120#64)) 4
  have code : saveCode = alloc :: frameSlots.map store := by unfold alloc; decide +kernel
  rw [code]
  refine ⟨rfl, spill_grants _ _ ?_⟩
  intro slot inside
  have bound : ∀ i ∈ frameSlots, i.index < 13 := by decide +kernel
  have sp : (alloc.step s).reg 2#5 = (frame s).base := by
    change ((s.advance 4).put 2#5 (s.reg 2 + (-1120#64))).reg 2#5 = _
    rw [Crypto.RISCV64.reg_put]
    simp [frame, Crypto.HMACSHA256.stackRegion, BitVec.sub_eq_add_neg]
  unfold frameSlotAddress savedOffset
  rw [sp]
  exact write64_granted s.mem (frame s) w aligned _ (by omega)
    (by have := bound slot inside; change 1008 + 8 * slot.index + 8 ≤ 1120; omega)

theorem restore_grants (u : CPU)
    (allowed : ∀ slot ∈ frameSlots, (Access.read (frameSlotAddress 1008 u slot) .double).permitted u.mem = true) :
    DataGrants restoreCode u := by
  have code : restoreCode = frameSlots.map reload ++ [scalar (.addi 2 2 1120) 4, scalar .ret 2] := by
    decide +kernel
  rw [code, dataGrants_append]
  exact ⟨reload_grants _ _ (fun _ h => h) allowed, rfl, rfl, trivial⟩

end Crypto.Secp256k1.Sign.RISCV64
