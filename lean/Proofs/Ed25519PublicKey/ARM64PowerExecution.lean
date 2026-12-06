import Proofs.Ed25519PublicKey.ARM64PowerReplay

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Reference.SHA512Block (Word)

def powerSaved (s : Arm64.State) := runDecoded powerSave s
def powerEntered (s : Arm64.State) := runDecoded powerSetup (powerSaved s)

def powerPrefix (base : Word) (s : Arm64.State) : Nat → Arm64.State
  | 0 => powerEntered s
  | n+1 => powerRound base (powerPrefix base s n)

def powerFinished (base : Word) (s : Arm64.State) := powerPrefix base s 255
def powerCopied (base : Word) (s : Arm64.State) := runDecoded powerOutput (powerFinished base s)
def powerStatusReady (s : Arm64.State) := runDecoded [powerStatus] s
def powerReturned (base : Word) (s : Arm64.State) := runDecoded powerRestore (powerStatusReady (powerCopied base s))

theorem powerStatus_frame (s : Arm64.State) :
    (powerStatusReady s).sp = s.sp ∧ (powerStatusReady s).mem = s.mem ∧
      (powerStatusReady s).status = s.status ∧ (powerStatusReady s).pc = s.pc + 4#64 :=
  ⟨rfl, rfl, rfl, rfl⟩

def exponentRound (i : Fin 255) : Fin 255 := ⟨254 - i.val, by omega⟩

structure PowerPlacement (base : Word) (s : Arm64.State) : Prop where
  pc : s.pc = base
  text : (powerProgram base).CodeLoaded s.mem
  savePC : (powerSaved s).pc = base + 32#64
  saveLive : (powerSaved s).status = .Running
  enterLive : (powerEntered s).status = .Running
  rounds : ∀ i : Fin 255, PowerRoundPlacement base (powerPrefix base s i.val) (exponentRound i)
  finishPC : (powerFinished base s).pc = base + 128#64
  finishText : (powerProgram base).CodeLoaded (powerFinished base s).mem
  copyPC : (powerCopied base s).pc = base + 144#64
  copyLive : (powerCopied base s).status = .Running
  retLive : (powerReturned base s).status = .Running

structure PowerExecution (base : Word) (s : Arm64.State) : Prop where
  enter : PowerPath base s (powerEntered s)
  rounds : ∀ i : Fin 255, PowerRoundExecution base (powerPrefix base s i.val)
  ret : PowerPath base (powerFinished base s) (powerReturned base s)

attribute [local irreducible] runDecoded powerPrefix

set_option maxRecDepth 8192 in
theorem power_replays (base : Word) (s : Arm64.State) (place : PowerPlacement base s) : PowerExecution base s := by
  have save : PowerPath base s (powerSaved s) :=
    PowerPath.fragment power_decodes.1 (by simpa using place.pc) place.text place.saveLive
  have setup := PowerPath.fragment power_decodes.2.1 place.savePC (save.keepCode place.text) place.enterLive
  have output := PowerPath.fragment power_decodes.2.2.2.2.2.2.2.2.1
    place.finishPC place.finishText place.copyLive
  have status := PowerPath.fragment powerStatus_decodes place.copyPC
    (output.keepCode place.finishText) ((powerStatus_frame _).2.2.1.trans place.copyLive)
  have pc : (powerStatusReady (powerCopied base s)).pc = base + 148#64 := by
    rw [(powerStatus_frame _).2.2.2, place.copyPC, BitVec.add_assoc]
    rfl
  have restore := PowerPath.fragment power_decodes.2.2.2.2.2.2.2.2.2
    pc (status.keepCode (output.keepCode place.finishText)) place.retLive
  exact ⟨save.trans setup, fun i => powerRound_replays base _ (exponentRound i) (place.rounds i), output.trans (status.trans restore)⟩

end Crypto.Ed25519.PublicKey.ARM64
