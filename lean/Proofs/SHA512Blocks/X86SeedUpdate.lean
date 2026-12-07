import Proofs.SHA512Block.X86SeedUpdate
import Models.SHA512CallerRebindImage

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (update)

def skipRefill := updateNoPartialCode.take 1 ++ [⟨.jcc .e 89#64, 2⟩]
def skipBlocks := updateNoBlocksCode.take 2 ++ [⟨.jcc .e 28#64, 2⟩]
def noRefill (s : Cpu) := run skipRefill (updateDescriptor s)
def noBlocks (s : Cpu) := run skipBlocks (noRefill s)
def copyStart (s : Cpu) := run updateCopyArgsCode (noBlocks s)
def copied (s : Cpu) := seedCopyDone (copyStart s)
def updated (s : Cpu) := run updateRestoreCode (copied s)

set_option maxRecDepth 8192 in
theorem updateFragments :
    (update.take 7).mapM seedDecode = some updateSaveCode ∧
    (update.drop 7 |>.take 9).mapM seedDecode = some updateDescriptorCode ∧
    (update.drop 16 |>.take 2).mapM seedDecode = some skipRefill ∧
    (update.drop 42 |>.take 3).mapM seedDecode = some skipBlocks ∧
    (update.drop 53 |>.take 3).mapM seedDecode = some updateCopyArgsCode ∧
    (update.drop 56 |>.take 2).mapM seedDecode = some updateCopyTest ∧
    (update.drop 58 |>.take 5).mapM seedDecode = some updateCopyData ∧
    decodeChunk update[63]! = some updateCopyJump ∧
    (update.drop 64 |>.take 9).mapM seedDecode = some updateRestoreCode := by decide +kernel

abbrev RepairedUpdatePath := MachineSeedPath seedDecode update
abbrev RepairedUpdateAccess := MachineSeedAccess seedDecode update

structure FixedUpdatePlacement (base : Val) (rights : Authority) (s : Cpu) : Prop where
  save : RepairedUpdateAccess base rights s updateSaveCode
  descriptor : RepairedUpdateAccess base rights (updateSaved s) updateDescriptorCode
  refill : RepairedUpdateAccess base rights (updateDescriptor s) skipRefill
  blocks : RepairedUpdateAccess base rights (noRefill s) skipBlocks
  args : RepairedUpdateAccess base rights (noBlocks s) updateCopyArgsCode
  test : ∀ n ≤ 32, RepairedUpdateAccess base rights (seedCopyPrefix (copyStart s) n) updateCopyTest
  data : ∀ n < 32, RepairedUpdateAccess base rights (copyTested (seedCopyPrefix (copyStart s) n)) updateCopyData
  back : ∀ n < 32, RepairedUpdateAccess base rights (copyDataMoved (seedCopyPrefix (copyStart s) n)) [updateCopyJump]
  restore : RepairedUpdateAccess base rights (copied s) updateRestoreCode

set_option maxRecDepth 8192 in
private theorem copy_replays {base : Val} {rights : Authority} {s : Cpu}
    (inv : FixedUpdatePlacement base rights s) (n : Nat) (bound : n ≤ 32) :
    RepairedUpdatePath base rights (copyStart s) (seedCopyPrefix (copyStart s) n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have first := ih (by omega)
    have test := MachineSeedPath.fragment (inv.test n (by omega))
    have data := MachineSeedPath.fragment (inv.data n (by omega))
    have back := MachineSeedPath.fragment (inv.back n (by omega))
    exact first.trans (test.trans (data.trans back))

set_option maxRecDepth 8192 in
theorem fixedUpdate_replays {base : Val} {rights : Authority} {s : Cpu} (inv : FixedUpdatePlacement base rights s) :
    RepairedUpdatePath base rights s (updated s) := by
  have save := MachineSeedPath.fragment inv.save
  have descriptor := MachineSeedPath.fragment inv.descriptor
  have refill := MachineSeedPath.fragment inv.refill
  have blocks := MachineSeedPath.fragment inv.blocks
  have args := MachineSeedPath.fragment inv.args
  have data := copy_replays inv 32 (by decide)
  have last := MachineSeedPath.fragment (inv.test 32 (by decide))
  have restore := MachineSeedPath.fragment inv.restore
  exact save.trans (descriptor.trans (refill.trans (blocks.trans (args.trans (data.trans (last.trans restore))))))

end Crypto.SHA512Blocks.X86_64.Caller
