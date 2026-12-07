import Proofs.SHA512Blocks.RISCV64OrdinaryInit
import Proofs.SHA512Blocks.RISCV64WrapperPath

namespace Crypto.SHA512Blocks.RISCV64.Caller

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText segmentFromLoadedText BorrowedPhase)
open Crypto.SHA512CallerRebindImage.RISCV64 (entry update)

theorem initializedKeepsText {image : List (Array UInt8)} {base : Addr} {extent : Nat} {s : CPU}
    (first : SeedWrapperInitialization s) (text : CallerText image base extent s) :
    CallerText image base extent (initialized s) := by
  have saved := text.segment first.save (by decide +kernel) rfl
  have args := saved.segment first.args (by decide +kernel) rfl
  exact args.segment first.leaf (by decide +kernel) rfl

private theorem wrapParts :
    (entry.take 18) ++ seedWrapperUpdateImage ++ (entry.drop 21) = entry := by decide +kernel

set_option maxRecDepth 8192 in
def ordinaryUpdateArgs {base : Addr} (call : Invocation base) :
    SegmentAccess seedWrapperUpdateImage seedWrapperUpdate (initialized call.view) (updateEntry call.view) := by
  let s := call.view
  let ready := initialized s
  let pre := entry.take 18
  let post := entry.drop 21
  have first := wrapperInitSail_fromCaller call
  have rich := initializedKeepsText first (wrapperInitMemory_fromCaller call).wrapper
  have addr : ready.pc = s.pc + 38#64 := by
    rw [show ready.pc = _ from (seedInitCall_result _ first.data).returns,
      initEntry, (seedWrapperInit_effect _).1.ra, wrapperEntered,
      (caller_enter_execution s 208).2.1, BitVec.add_assoc]
    rfl
  have even : s.pc.toNat % 2 = 0 := by
    rw [show s.pc = base from call.caller.pc]
    have := call.caller.imageAligned
    omega
  have pcEven : ready.pc.toNat % 2 = 0 := by
    rw [addr, BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even]
    decide
  have noData : dataEvents seedWrapperUpdate ready = [] := rfl
  exact segmentFromLoadedText s.pc pre seedWrapperUpdateImage post seedWrapperUpdate
    addr pcEven (by rw [wrapParts]; exact rich.loaded) 88 rich.ram rich.exec (by decide +kernel)
    (by unfold ChunkPacked; decide +kernel)
    (by rw [noData]; simp) (by rw [noData]; simp)

set_option maxRecDepth 8192 in
theorem ordinaryUpdateEntry_borrowed {base : Addr} (call : Invocation base) :
    BorrowedPhase call.memory.scope.protected call.view (updateEntry call.view) := by
  let s := call.view
  have first := wrapperInitSail_fromCaller call
  have save : ScopedSeedPhase call.memory.scope s (wrapperEntered s) :=
    ScopedSeedPhase.segment first.save seedWrapper_save_checked.1 seedWrapper_save_checked.2 seedWrapperSave_decode
  have initArgs : ScopedSeedPhase call.memory.scope (wrapperEntered s) (initEntry s) :=
    ScopedSeedPhase.segment first.args seedWrapper_initArgs_checked.1 seedWrapper_initArgs_checked.2 seedWrapperInitArgs_decode
  have leaf : ScopedSeedPhase call.memory.scope (initEntry s) (initialized s) :=
    seedInitCall_borrowed _ first.leaf
  have next : ScopedSeedPhase call.memory.scope (initialized s) (updateEntry s) :=
    ScopedSeedPhase.segment (ordinaryUpdateArgs call) seedWrapper_updateArgs_checked.1 seedWrapper_updateArgs_checked.2
      seedWrapperUpdateArgs_decode
  exact BorrowedPhase.fromSeed (save.trans (initArgs.trans (leaf.trans next))) call.scoped

end Crypto.SHA512Blocks.RISCV64.Caller
