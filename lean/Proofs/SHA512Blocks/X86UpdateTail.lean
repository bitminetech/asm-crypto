import Proofs.SHA512Blocks.X86SeedUpdate

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64

def tailCopyStart (s : Cpu) := run updateCopyArgsCode s
def tailCopied (s : Cpu) (count : Nat) := copyTested (seedCopyPrefix (tailCopyStart s) count)
def tailReturned (s : Cpu) (count : Nat) := run updateRestoreCode (tailCopied s count)

structure UpdateTailPlacement (base : Val) (rights : Authority) (s : Cpu) (count : Nat) : Prop where
  args : RepairedUpdateAccess base rights s updateCopyArgsCode
  test : ∀ n ≤ count, RepairedUpdateAccess base rights (seedCopyPrefix (tailCopyStart s) n) updateCopyTest
  data : ∀ n < count, RepairedUpdateAccess base rights (copyTested (seedCopyPrefix (tailCopyStart s) n)) updateCopyData
  back : ∀ n < count, RepairedUpdateAccess base rights (copyDataMoved (seedCopyPrefix (tailCopyStart s) n)) [updateCopyJump]
  restore : RepairedUpdateAccess base rights (tailCopied s count) updateRestoreCode

set_option maxRecDepth 8192 in
private theorem copyPrefix_replays {base : Val} {rights : Authority} {s : Cpu} {count : Nat}
    (inv : UpdateTailPlacement base rights s count) (n : Nat) (bound : n ≤ count) :
    RepairedUpdatePath base rights (tailCopyStart s) (seedCopyPrefix (tailCopyStart s) n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have first := ih (by omega)
    have test := MachineSeedPath.fragment (inv.test n (by omega))
    have data := MachineSeedPath.fragment (inv.data n (by omega))
    have back := MachineSeedPath.fragment (inv.back n (by omega))
    exact first.trans (test.trans (data.trans back))

theorem updateTail_replays {base : Val} {rights : Authority} {s : Cpu} {count : Nat}
    (inv : UpdateTailPlacement base rights s count) : RepairedUpdatePath base rights s (tailReturned s count) := by
  have arguments := MachineSeedPath.fragment inv.args
  have body := copyPrefix_replays inv count (Nat.le_refl count)
  have stop := MachineSeedPath.fragment (inv.test count (Nat.le_refl count))
  have restore := MachineSeedPath.fragment inv.restore
  exact arguments.trans (body.trans (stop.trans restore))

end Crypto.SHA512Blocks.X86_64.Caller
