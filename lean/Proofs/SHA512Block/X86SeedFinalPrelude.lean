import Proofs.SHA512Block.X86SeedZeroPrefix
import Proofs.SHA512Block.X86SeedCopyReplay

namespace Crypto.SHA512Block.X86_64

open X86 Crypto.Baseline

abbrev FinalPath := SeedPath finalImage
abbrev FinalAccess := SeedAccess finalImage

structure SeedZeroPlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  test : ∀ i ≤ 95, FinalAccess base authority (zeroPrefix s i) finalZeroTest
  clear : ∀ i < 95, FinalAccess base authority (zeroTested (zeroPrefix s i)) finalZeroByte

set_option maxRecDepth 8192 in
theorem zeroPrefix_replays (base : Val) (authority : Authority) (s : Cpu)
    (place : SeedZeroPlacement base authority s) (n : Nat) (bound : n ≤ 95) :
    FinalPath base authority s (zeroPrefix s n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih =>
    have prev := ih (by omega)
    have guard := SeedPath.fragment (place.test n (by omega))
    have step := SeedPath.fragment (place.clear n (by omega))
    exact prev.trans (guard.trans step)

theorem zeroFinished_replays (base : Val) (authority : Authority) (s : Cpu)
    (place : SeedZeroPlacement base authority s) : FinalPath base authority s (zeroFinished s) :=
  (zeroPrefix_replays base authority s place 95 (by decide)).trans
    (SeedPath.fragment (place.test 95 (by decide)))

def finalSaved (s : Cpu) := run finalSaveCode s
def finalMarked (s : Cpu) := run finalMarkerCode (finalSaved s)
def finalPadded (s : Cpu) := zeroFinished (finalMarked s)
def finalSkipped (s : Cpu) := run finalOnlyOneBlock (finalPadded s)
def finalLength (s : Cpu) := run finalLengthCode (finalSkipped s)
def finalCallSite (s : Cpu) := run finalCompressArgs (finalLength s)
def finalBlockEntry (s : Cpu) := step finalCompressCall (finalCallSite s)

structure SeedFinalPreludePlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : FinalAccess base authority s finalSaveCode
  mark : FinalAccess base authority (finalSaved s) finalMarkerCode
  clear : SeedZeroPlacement base authority (finalMarked s)
  skip : FinalAccess base authority (finalPadded s) finalOnlyOneBlock
  length : FinalAccess base authority (finalSkipped s) finalLengthCode
  arguments : FinalAccess base authority (finalLength s) finalCompressArgs

attribute [local irreducible] run zeroFinished

theorem finalPrelude_replays (base : Val) (authority : Authority) (s : Cpu)
    (place : SeedFinalPreludePlacement base authority s) : FinalPath base authority s (finalCallSite s) := by
  have save := SeedPath.fragment place.save
  have mark := SeedPath.fragment place.mark
  have clear := zeroFinished_replays base authority (finalMarked s) place.clear
  have skip := SeedPath.fragment place.skip
  have length := SeedPath.fragment place.length
  have args := SeedPath.fragment place.arguments
  exact save.trans (mark.trans (clear.trans (skip.trans (length.trans args))))

end Crypto.SHA512Block.X86_64
