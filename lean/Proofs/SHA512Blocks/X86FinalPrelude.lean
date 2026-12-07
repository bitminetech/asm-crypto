import Proofs.SHA512Blocks.X86FinalHandoff
import Proofs.SHA512Block.X86SeedFinalPrelude
import Proofs.SHA512OneShot.X86FinalizeControl

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86
open Crypto.Baseline (Authority)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512CallerRebindImage.X86_64 (final)

def chooseShort : List Instr := finalOnlyOneBlock.take 3 ++ [⟨.jcc .b 42#64, 2⟩]
def chooseDone (s : Cpu) := run chooseShort (finalPadded s)
def lengthDone (s : Cpu) := run finalLengthCode (chooseDone s)
def pointData (s : Cpu) := run (finalCompressArgs.take 2) (lengthDone s)

set_option maxRecDepth 8192 in
theorem finalFragments :
    (final.take 7).mapM seedDecode = some finalSaveCode ∧
    ((final.drop 7).take 7).mapM seedDecode = some finalMarkerCode ∧
    ((final.drop 14).take 2).mapM seedDecode = some finalZeroTest ∧
    ((final.drop 16).take 3).mapM seedDecode = some finalZeroByte ∧
    ((final.drop 19).take 4).mapM seedDecode = some chooseShort ∧
    ((final.drop 33).take 8).mapM seedDecode = some finalLengthCode ∧
    ((final.drop 41).take 2).mapM seedDecode = some (finalCompressArgs.take 2) ∧
    ((final.drop 46).take 24).mapM seedDecode = some finalEmitCode ∧
    (final.drop 70).mapM seedDecode = some finalRestoreCode := by decide +kernel

abbrev RepairedFinalPath := MachineSeedPath seedDecode final
abbrev RepairedFinalAccess := MachineSeedAccess seedDecode final

structure FixedFinalPrelude (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : RepairedFinalAccess base authority s finalSaveCode
  marker : RepairedFinalAccess base authority (finalSaved s) finalMarkerCode
  test : ∀ i ≤ 95, RepairedFinalAccess base authority (zeroPrefix (finalMarked s) i) finalZeroTest
  clear : ∀ i < 95, RepairedFinalAccess base authority (zeroTested (zeroPrefix (finalMarked s) i)) finalZeroByte
  choose : RepairedFinalAccess base authority (finalPadded s) chooseShort
  length : RepairedFinalAccess base authority (chooseDone s) finalLengthCode
  arguments : RepairedFinalAccess base authority (lengthDone s) (finalCompressArgs.take 2)

set_option maxRecDepth 8192 in
private theorem padding_replays {base : Val} {authority : Authority} {s : Cpu}
    (inv : FixedFinalPrelude base authority s) (n : Nat) (range : n ≤ 95) :
    RepairedFinalPath base authority (finalMarked s) (zeroPrefix (finalMarked s) n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have before := ih (by omega)
    have test := MachineSeedPath.fragment (inv.test n (by omega))
    have clear := MachineSeedPath.fragment (inv.clear n (by omega))
    exact before.trans (test.trans clear)

set_option maxRecDepth 8192 in
theorem prelude_replays {base : Val} {authority : Authority} {s : Cpu}
    (inv : FixedFinalPrelude base authority s) : RepairedFinalPath base authority s (pointData s) := by
  have save := MachineSeedPath.fragment inv.save
  have mark := MachineSeedPath.fragment inv.marker
  have clear := padding_replays inv 95 (by decide)
  have finish := MachineSeedPath.fragment (inv.test 95 (by decide))
  have choose := MachineSeedPath.fragment inv.choose
  have length := MachineSeedPath.fragment inv.length
  have args := MachineSeedPath.fragment inv.arguments
  exact save.trans (mark.trans (clear.trans (finish.trans (choose.trans (length.trans args)))))

theorem chooseShort_effect (s : Cpu) (length : Val) (live : s.ms = none)
    (count : s.mem.readSize .q (s.regs.get .rbx + 64#64) = length)
    (target : (length &&& 127#64).toNat < 112 → canonical (s.rip + 56#64) = true) :
    Crypto.SHA512OneShot.X86_64.PadBranchView s (run chooseShort s) length 56#64 :=
  Crypto.SHA512OneShot.X86_64.padBranch_effect_at s length 42#64 live count target

end Crypto.SHA512Blocks.X86_64.Caller
