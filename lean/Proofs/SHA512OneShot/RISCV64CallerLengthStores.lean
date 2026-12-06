import Proofs.SHA512OneShot.RISCV64CallerLengthPrelude
import Proofs.SHA512OneShot.RISCV64LengthStoreAdmission
import Proofs.SHA512Block.RISCV64SeedLengthPublicTrace

namespace Crypto.SHA512OneShot.RISCV64

open Crypto.RISCV64 (Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.SHA512Block.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace forwardEven)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.Keccak256 (logical_read_one logical_write_one)

private abbrev image := Crypto.SHA512SeedImage.RISCV64.final

abbrev Invocation.lengthStoreStart {base : Addr} (call : Invocation base) := lengthStart call.lengthEntry
abbrev Invocation.lengthStored {base : Addr} (call : Invocation base) := runLengthStores call.lengthStoreStart 8

theorem callerLengthFound {base : Addr} (call : Invocation base) :
    call.lengthEntry.mem.read64 (call.lengthEntry.reg 8#5 + 64#64) = call.countWord :=
  (finalCompressorsFromCaller call).stored

theorem callerLengthStoreArgs {base : Addr} (call : Invocation base) :
    LengthSetup call.lengthEntry call.lengthStoreStart call.countWord :=
  Crypto.SHA512OneShot.RISCV64.lengthSetup_effect call.lengthEntry call.countWord (callerLengthFound call)

theorem callerLengthStoreAddr {base : Addr} (call : Invocation base) :
    call.lengthStoreStart.reg 28#5 = call.floor + 1048#64 := by
  rw [(callerLengthStoreArgs call).pointer, (callerLengthGeometry call).buffer, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
theorem callerLengthStoreMemory {base : Addr} (call : Invocation base) :
    LengthStoreMemory (base + 384#64) call.lengthStoreStart := by
  have k := callerLengthStoreArgs call
  have buf := callerLengthStoreAddr call
  have pc : call.lengthStoreStart.pc = base + 384#64 + 140#64 := by
    rw [k.cursor, (callerLengthGeometry call).pc, BitVec.add_assoc]
    rfl
  have frameRAM := call.spanRAM call.memory.frame call.caller.memory.frameValid (by change 0 < 1184; decide)
    (fun p h => .inr (.inr h))
  obtain ⟨_, path⟩ := callerLengthSetup_trace call
  have text := (call.codeSlice image 384 310 (by decide) (by decide) (by decide +kernel) call.caller.code.finalCode).native path
  refine ⟨text, pc, ?_, k.index, ?_, ?_, ?_⟩
  · rw [pc]
    have h := call.caller.imageAligned
    exact forwardEven _ 140 (forwardEven _ 384 (by omega) (by decide)) (by decide)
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

def callerLengthStorePlacement {base : Addr} (call : Invocation base) :=
  lengthStores_fromMemory (callerLengthStoreMemory call)

theorem callerLengthStored_trace {base : Addr} (call : Invocation base) :
    ∃ es, BorrowedSailTrace call.memory.scope.protected call.view es call.lengthStored := by
  obtain ⟨_, prior⟩ := callerLengthSetup_trace call
  have grants := call.scoped.preserved prior.permissions
  let place := callerLengthStorePlacement call
  obtain ⟨_, ran, _, _, _⟩ := seedLengthStores_sailTracePublic_count place place grants grants ⟨rfl, fun _ _ => rfl⟩ 8 (by decide)
  exact ⟨_, prior.append ran⟩

end Crypto.SHA512OneShot.RISCV64
