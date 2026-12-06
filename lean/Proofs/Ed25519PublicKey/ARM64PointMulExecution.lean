import Proofs.Ed25519PublicKey.ARM64PointMulReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

def mulSaved (s : Arm64.State) := runDecoded mulSave s
def mulPointers (s : Arm64.State) := runDecoded mulPointerCode (mulSaved s)
def mulBaseSaved (s : Arm64.State) := runDecoded mulBaseCode (mulPointers s)
def mulNeutral (s : Arm64.State) := runDecoded neutralCode (mulBaseSaved s)
def mulEntered (s : Arm64.State) := runDecoded mulIndexCode (mulNeutral s)

def mulPrefix (s : Arm64.State) : Nat → Arm64.State
  | 0 => mulEntered s
  | n + 1 => mulRound (mulPrefix s n)

def mulFinished (s : Arm64.State) := mulPrefix s 256
def mulOutput (s : Arm64.State) := runDecoded mulOutputCode (mulFinished s)
def mulReturned (s : Arm64.State) := runDecoded mulRestore (mulOutput s)

structure MulEntryPlacement (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  text : (pointMulProgram base).CodeLoaded s.mem
  savedPC : (mulSaved s).pc = base + 32#64
  savedLive : (mulSaved s).status = .Running
  pointersPC : (mulPointers s).pc = base + 44#64
  pointersLive : (mulPointers s).status = .Running
  basePC : (mulBaseSaved s).pc = base + 140#64
  baseLive : (mulBaseSaved s).status = .Running
  neutralPC : (mulNeutral s).pc = base + 204#64
  neutralLive : (mulNeutral s).status = .Running
  enteredLive : (mulEntered s).status = .Running

structure PointMulPlacement (base : Word) (s : Arm64.State) : Prop where
  entry : MulEntryPlacement base s
  round : ∀ i : Fin 256, MulRoundPlacement base (mulPrefix s i.val)
  outputPC : (mulFinished s).pc = base + 312#64
  outputText : (pointMulProgram base).CodeLoaded (mulFinished s).mem
  outputLive : (mulOutput s).status = .Running
  retPC : (mulOutput s).pc = base + 412#64
  returned : (mulReturned s).status = .Running

structure PointMulExecution (base : Word) (s : Arm64.State) : Prop where
  entry : MulPath base s (mulEntered s)
  round : ∀ i : Fin 256, MulRoundExecution base (mulPrefix s i.val)
  ret : MulPath base (mulFinished s) (mulReturned s)

attribute [local irreducible] runDecoded mulPrefix

set_option maxRecDepth 8192 in
theorem mulEntry_replays (base : Word) (s : Arm64.State) (place : MulEntryPlacement base s) :
    MulPath base s (mulEntered s) := by
  have checked := pointMul_decodes
  have save : MulPath base s (mulSaved s) := MulPath.fragment checked.1 (by simpa using place.pc) place.text place.savedLive
  have ptr := MulPath.fragment checked.2.1 place.savedPC (save.keepCode place.text) place.pointersLive
  have ready := save.trans ptr
  have copy := MulPath.fragment checked.2.2.1 place.pointersPC (ready.keepCode place.text) place.baseLive
  have loaded := ready.trans copy
  have ident := MulPath.fragment checked.2.2.2.1 place.basePC (loaded.keepCode place.text) place.neutralLive
  have before := loaded.trans ident
  have counter := MulPath.fragment checked.2.2.2.2.1 place.neutralPC (before.keepCode place.text) place.enteredLive
  exact before.trans counter

set_option maxRecDepth 8192 in
theorem pointMul_replays (base : Word) (s : Arm64.State) (place : PointMulPlacement base s) :
    PointMulExecution base s := by
  have checked := pointMul_decodes
  have copied := MulPath.fragment checked.2.2.2.2.2.2.2.2.2.2.2.2.1 place.outputPC place.outputText place.outputLive
  have epilogue := MulPath.fragment checked.2.2.2.2.2.2.2.2.2.2.2.2.2 place.retPC
    (copied.keepCode place.outputText) place.returned
  exact ⟨mulEntry_replays base s place.entry, fun i => mulRound_replays base _ (place.round i), copied.trans epilogue⟩

end Crypto.Ed25519.PublicKey.ARM64
