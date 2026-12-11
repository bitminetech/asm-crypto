import Proofs.SHA512Update.RISCV64TailAdmission

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (ChunkPacked)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64
open Crypto.SHA512Blocks.RISCV64.Caller (SHAUpdateReturnMemory seedUpdateReturn_fromMemory)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace forwardEven segmentFromLoadedText)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)

set_option maxRecDepth 8192 in
theorem CallerMemory.return_admission {base s stage message extent events}
    (c : CallerMemory base s message extent)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events stage)
    (pc : stage.pc = base + 190#64)
    (sp : stage.reg 2#5 = s.reg 2#5 - 112#64)
    (saved : ∀ i : Fin 13,
      stage.mem.read64 (stage.reg 2#5 + BitVec.ofNat 64 (8 * i.val)) = s.reg (frameSlot i.val).register) :
    ReturnPlacement s stage := by
  let status := returnReady stage
  have stageText := c.updateCode.native path
  have evenBase : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have split : update.take 66 ++ seedUpdateStatusImage ++ update.drop 67 = update := by decide +kernel
  have placed : SegmentAccess seedUpdateStatusImage seedFinalizeStatus stage status :=
    segmentFromLoadedText base (update.take 66) seedUpdateStatusImage (update.drop 67)
      seedFinalizeStatus pc (pc.symm ▸ forwardEven base 190 evenBase (by decide))
      (by rw [split]; exact stageText.loaded) (byteLength update + 2) stageText.ram stageText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have stat := seedFinalizeStatus_effect stage
  have statPC : status.pc = base + 192#64 := by
    rw [show status.pc = _ from stat.2.2.2, pc, BitVec.add_assoc]
    rfl
  have statSP : status.reg 2#5 = (stackRegion s).base + BitVec.ofNat 64 752 := by
    rw [show status.reg 2#5 = _ from stat.2.1, sp]
    change s.reg 2#5 - 112#64 = s.reg 2#5 - 864#64 + 752#64
    bv_omega
  have restore : SHAUpdateReturnMemory base status := by
    refine ⟨stageText.segment placed status_checked.1 rfl, statPC,
      statPC.symm ▸ forwardEven base 192 evenBase (by decide), ?_, ?_, ?_⟩
    · rw [show status.reg 2#5 = _ from stat.2.1, sp, BitVec.toNat_sub]
      have := c.stackAligned
      change (2^64 - 112 + (s.reg 2#5).toNat) % 2^64 % 8 = 0
      omega
    · rw [statSP]
      exact c.stackRAM.offset (by decide) (by decide)
    · intro j hj
      rw [show status.mem = _ from stat.2.2.1, statSP, BitVec.add_assoc, ← BitVec.ofNat_add]
      exact path.keepsRead _ _ (c.stackRead _ (caller_region_contains_offset _ c.stack_valid _
        (by change 752 + j < 864; omega)))
  exact ⟨placed, seedUpdateReturn_fromMemory restore, sp, c.returnEven, saved⟩

end Crypto.SHA512Update.RISCV64
