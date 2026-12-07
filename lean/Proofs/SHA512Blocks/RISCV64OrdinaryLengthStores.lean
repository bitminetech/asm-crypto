import Proofs.SHA512Blocks.RISCV64OrdinaryLengthStoreLoop
import Proofs.SHA512Block.RISCV64SeedLengthPublicTrace

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace forwardEven)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one byteLength)

private abbrev image := Crypto.SHA512CallerRebindImage.RISCV64.final
private abbrev imageBytes := byteLength image + 2

abbrev Invocation.lengthStoreStart {base : Addr} (call : Invocation base) :=
  Crypto.SHA512OneShot.RISCV64.lengthStart (lengthEntry call)

abbrev Invocation.lengthStored {base : Addr} (call : Invocation base) := runLengthStores call.lengthStoreStart 8

theorem ordinaryLengthStoreArgs {base : Addr} (call : Invocation base) :
    Crypto.SHA512OneShot.RISCV64.LengthSetup (lengthEntry call) call.lengthStoreStart
      ((lengthEntry call).mem.read64 ((lengthEntry call).reg 8#5 + 64#64)) :=
  Crypto.SHA512OneShot.RISCV64.lengthSetup_effect (lengthEntry call) _ rfl

theorem ordinaryLengthStoreAddr {base : Addr} (call : Invocation base) :
    call.lengthStoreStart.reg 28#5 = call.memory.frame.base + 1048#64 := by
  rw [(ordinaryLengthStoreArgs call).pointer, (ordinaryLengthGeometry call).buffer]
  change call.view.reg 2#5 - 320#64 + 72#64 + 112#64 = call.view.reg 2#5 - 1184#64 + 1048#64
  simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem ordinaryLengthStoreMemory {base : Addr} (call : Invocation base) :
    OrdinaryLengthStoreMemory (base + 464#64) call.lengthStoreStart := by
  have k := ordinaryLengthStoreArgs call
  have buf := ordinaryLengthStoreAddr call
  have pc : call.lengthStoreStart.pc = base + 464#64 + 144#64 := by
    rw [k.cursor, (ordinaryLengthGeometry call).pc, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := ordinaryLengthSetup_borrowed call
  have text := (call.codeSlice image 464 imageBytes (by decide +kernel) (by decide +kernel) (by unfold imageBytes; omega) call.caller.code.finalCode).native path
  refine ⟨text, pc, ?_, k.index, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 144 (forwardEven _ 464 (by omega) (by decide)) (by decide)
  · rw [buf]
    exact frameRAM.offset (k := 1048) (size := 16) (by change 1048 + 16 ≤ 1184; decide) (by decide)
  · intro j hj
    rw [buf, BitVec.add_assoc, ← show BitVec.ofNat 64 1048 = 1048#64 from rfl, ← BitVec.ofNat_add]
    exact path.keepsRead _ 1 (logical_read_one call.caller.memory (.inr (.inr (.inl (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 1048 + j < 1184; omega))))))
  · intro j hj
    change call.lengthStoreStart.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
    rw [allPerm_eq_of_perm path.permissions, buf, BitVec.add_assoc,
      ← show BitVec.ofNat 64 1048 = 1048#64 from rfl, ← BitVec.ofNat_add]
    exact logical_write_one call.caller.memory (.inr (caller_region_contains_offset _
      call.caller.memory.frameValid _ (by change 1048 + j < 1184; omega)))

def ordinaryLengthStorePlacement {base : Addr} (call : Invocation base) :=
  ordinaryLengthStores_fromMemory (ordinaryLengthStoreMemory call)

theorem ordinaryLengthStored_borrowed {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.lengthStored := by
  obtain ⟨_, prior⟩ := ordinaryLengthSetup_borrowed call
  have grants := call.scoped.preserved prior.permissions
  let place := ordinaryLengthStorePlacement call
  obtain ⟨_, ran, _, _, _⟩ := seedLengthStores_sailTracePublic_count place place grants grants ⟨rfl, fun _ _ => rfl⟩ 8 (by decide)
  exact ⟨_, prior.append ran⟩

end Crypto.SHA512Blocks.RISCV64.Caller
