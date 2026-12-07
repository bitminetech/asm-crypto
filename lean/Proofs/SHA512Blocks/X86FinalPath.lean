import Proofs.SHA512Blocks.X86SeedFinalization
import Proofs.SHA512OneShot.X86FinalClear

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (decodeAt)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512OneShot.X86_64 (clearIndex clearWord clearPrefix)
open Crypto.SHA512CallerRebindImage.X86_64 (final)

def paddingCount (length : Val) := 127 - length.toNat % 128
def padded (s : Cpu) (length : Val) := zeroTested (zeroPrefix (finalMarked s) (paddingCount length))
def selected (s : Cpu) (length : Val) := run chooseShort (padded s length)

def extraArguments : List Instr := finalCompressArgs.take 2 ++ shortArgs
def extraTarget := seedCall 193#64
def extraCall (s : Cpu) := run extraArguments s
def extraEntry (s : Cpu) := step extraTarget (extraCall s)
def extraReturned (s : Cpu) := returned 1 (extraEntry s)
def clearStart (s : Cpu) := run [clearIndex] (extraReturned s)
def cleared (s : Cpu) := clearPrefix (clearStart s) 14

def finalLengthSite (s : Cpu) (length : Val) :=
  if length.toNat % 128 < 112 then selected s length else cleared (selected s length)
def lengthWords (s : Cpu) := run finalLengthCode s
def lastBuffers (s : Cpu) := run (finalCompressArgs.take 2) (lengthWords s)
def lastEntry (s : Cpu) := shortEntry (lastBuffers s)
def lastReturned (s : Cpu) := returned 1 (lastEntry s)
def finalEmitted (s : Cpu) := run finalEmitCode (lastReturned s)
def finalDone (s : Cpu) (length : Val) := run finalRestoreCode (finalEmitted (finalLengthSite s length))

private theorem extraDecoded : decodeAt seedDecode final 90 = some extraTarget := by decide +kernel

structure FinalPaddingPlacement (base : Val) (rights : Authority) (s : Cpu) (length : Val) : Prop where
  save : RepairedFinalAccess base rights s finalSaveCode
  marker : RepairedFinalAccess base rights (finalSaved s) finalMarkerCode
  test : ∀ i ≤ paddingCount length, RepairedFinalAccess base rights (zeroPrefix (finalMarked s) i) finalZeroTest
  clear : ∀ i < paddingCount length, RepairedFinalAccess base rights (zeroTested (zeroPrefix (finalMarked s) i)) finalZeroByte
  choose : RepairedFinalAccess base rights (padded s length) chooseShort

structure FinalExtraPlacement (base : Val) (rights : Authority) (s : Cpu) : Prop where
  args : RepairedFinalAccess base rights s extraArguments
  branch : SeedCallPlacement final base rights (extraCall s) 90 193#64
  compressor : Subcall (extraEntry s) 1#64
  reset : RepairedFinalAccess base rights (extraReturned s) [clearIndex]
  clear : ∀ i < 14, RepairedFinalAccess base rights (clearPrefix (clearStart s) i) clearWord

structure FinalPlacement (base : Val) (rights : Authority) (s : Cpu) (length : Val) : Prop where
  padding : FinalPaddingPlacement base rights s length
  extra : 112 ≤ length.toNat % 128 → FinalExtraPlacement base rights (selected s length)
  encodeLength : RepairedFinalAccess base rights (finalLengthSite s length) finalLengthCode
  buffers : RepairedFinalAccess base rights (lengthWords (finalLengthSite s length)) (finalCompressArgs.take 2)
  lastArgs : RepairedFinalAccess base rights (lastBuffers (finalLengthSite s length)) shortArgs
  lastBranch : SeedCallPlacement final base rights (shortCall (lastBuffers (finalLengthSite s length))) 163 120#64
  last : Subcall (lastEntry (finalLengthSite s length)) 1#64
  output : RepairedFinalAccess base rights (lastReturned (finalLengthSite s length)) finalEmitCode
  restore : RepairedFinalAccess base rights (finalEmitted (finalLengthSite s length)) finalRestoreCode

structure ExtraPath (base : Val) (rights : Authority) (s : Cpu) : Prop where
  args : RepairedFinalPath base rights s (extraCall s)
  call : MachineSeedCallView seedDecode final base rights (extraCall s) (extraEntry s) 193#64
  core : ∃ ops es, BlockReplay (extraEntry s).rip (authority (extraEntry s) (snapshot (extraEntry s) 1#64))
    (extraEntry s) ops es (extraReturned s)
  close : RepairedFinalPath base rights (extraReturned s) (cleared s)

structure FinalPath (base : Val) (rights : Authority) (s : Cpu) (length : Val) : Prop where
  pad : RepairedFinalPath base rights s (selected s length)
  extra : 112 ≤ length.toNat % 128 → ExtraPath base rights (selected s length)
  prepare : RepairedFinalPath base rights (finalLengthSite s length) (shortCall (lastBuffers (finalLengthSite s length)))
  call : MachineSeedCallView seedDecode final base rights (shortCall (lastBuffers (finalLengthSite s length)))
    (lastEntry (finalLengthSite s length)) 120#64
  core : ∃ ops es, BlockReplay (lastEntry (finalLengthSite s length)).rip
    (authority (lastEntry (finalLengthSite s length)) (snapshot (lastEntry (finalLengthSite s length)) 1#64))
    (lastEntry (finalLengthSite s length)) ops es (lastReturned (finalLengthSite s length))
  close : RepairedFinalPath base rights (lastReturned (finalLengthSite s length)) (finalDone s length)

set_option maxRecDepth 8192 in
private theorem zero_replays {base : Val} {rights : Authority} {s : Cpu} {length : Val}
    (inv : FinalPaddingPlacement base rights s length) (n : Nat) (fit : n ≤ paddingCount length) :
    RepairedFinalPath base rights (finalMarked s) (zeroPrefix (finalMarked s) n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih => exact (ih (by omega)).trans ((MachineSeedPath.fragment (inv.test n (by omega))).trans
      (MachineSeedPath.fragment (inv.clear n (by omega))))

private theorem clear_replays {base : Val} {rights : Authority} {s : Cpu}
    (inv : FinalExtraPlacement base rights s) (n : Nat) (fit : n ≤ 14) :
    RepairedFinalPath base rights (clearStart s) (clearPrefix (clearStart s) n) := by
  induction n with
  | zero => exact ⟨[], [], .nil _⟩
  | succ n ih => exact (ih (by omega)).trans (MachineSeedPath.fragment (inv.clear n (by omega)))

set_option maxRecDepth 8192 in
private theorem extra_replays {base : Val} {rights : Authority} {s : Cpu} (inv : FinalExtraPlacement base rights s) :
    ExtraPath base rights s := by
  have args := MachineSeedPath.fragment inv.args
  have dispatch := machineSeedCall_replays seedDecode final base rights (extraCall s) 90 193#64 (by decide)
    extraDecoded inv.branch
  obtain ⟨ops, events, native, _, _⟩ := inv.compressor.publicTrace inv.compressor ⟨by constructor <;> rfl, rfl⟩ rfl
  have reset : RepairedFinalPath base rights (extraReturned s) (clearStart s) := MachineSeedPath.fragment inv.reset
  have tail : RepairedFinalPath base rights (extraReturned s) (cleared s) :=
    reset.trans (clear_replays inv 14 (by decide))
  exact ⟨args, dispatch, ⟨ops, events, native⟩, tail⟩

set_option maxRecDepth 8192 in
theorem final_replays {base : Val} {rights : Authority} {s : Cpu} {length : Val}
    (inv : FinalPlacement base rights s length) : FinalPath base rights s length := by
  have initial := (MachineSeedPath.fragment inv.padding.save).trans (MachineSeedPath.fragment inv.padding.marker)
  have cleared := zero_replays inv.padding (paddingCount length) (Nat.le_refl _)
  have gate := (MachineSeedPath.fragment (inv.padding.test (paddingCount length) (Nat.le_refl _))).trans
    (MachineSeedPath.fragment inv.padding.choose)
  obtain ⟨args, call⟩ := shortReplay base rights (lastBuffers (finalLengthSite s length)) inv.lastArgs inv.lastBranch
  obtain ⟨ops, events, native, _, _⟩ := inv.last.publicTrace inv.last ⟨by constructor <;> rfl, rfl⟩ rfl
  have prep := (MachineSeedPath.fragment inv.encodeLength).trans ((MachineSeedPath.fragment inv.buffers).trans args)
  have close := (MachineSeedPath.fragment inv.output).trans (MachineSeedPath.fragment inv.restore)
  exact ⟨initial.trans (cleared.trans gate), fun two => extra_replays (inv.extra two), prep, call,
    ⟨ops, events, native⟩, close⟩

end Crypto.SHA512Blocks.X86_64.Caller
