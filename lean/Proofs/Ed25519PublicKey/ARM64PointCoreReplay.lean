import Proofs.Ed25519PublicKey.ARM64PointFieldCall
import Proofs.Ed25519PublicKey.ARM64PointSnapshot

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded)
open Crypto.Ed25519.PublicKey.RISCV64 (PointOperation)
open Crypto.Poly1305.ARM64 (callerEnter callerLeave Replay checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.Reference.SHA512Block (Word)

def pointSaveCode (op : PointOperation) := callerEnter (coreLocals op)
def pointRestoreCode (op : PointOperation) := callerLeave (coreLocals op)

def pointSaved (op : PointOperation) (s : Arm64.State) := runDecoded (pointSaveCode op) s
def pointTarget (op : PointOperation) (s : Arm64.State) := runDecoded captureSetup (pointSaved op s)
def pointLeft (op : PointOperation) (s : Arm64.State) := runDecoded pointSnapshotLeft (pointTarget op s)
def pointOperands (op : PointOperation) (s : Arm64.State) :=
  match op with
  | .addition => runDecoded pointSnapshotRight (pointLeft .addition s)
  | .doubling => pointLeft .doubling s

def pointFieldPrefix (op : PointOperation) (s : Arm64.State) : Nat → Arm64.State
  | 0 => pointOperands op s
  | n + 1 =>
    if valid : n < (pointCallList op).length then fieldCallReturned op ⟨n, valid⟩ (pointFieldPrefix op s n)
    else pointFieldPrefix op s n

def pointWorked (op : PointOperation) (s : Arm64.State) := pointFieldPrefix op s (pointCallList op).length
def pointReturned (op : PointOperation) (s : Arm64.State) := runDecoded (pointRestoreCode op) (pointWorked op s)

def PointPath (op : PointOperation) (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (pointProgram op base) s code events out ∧ code.all localInstruction = true

private theorem pointPath_trans {op : PointOperation} {base : Word} {s t u : Arm64.State}
    (front : PointPath op base s t) (back : PointPath op base t u) : PointPath op base s u := by
  obtain ⟨a, ae, ar, aa⟩ := front
  obtain ⟨b, be, br, ba⟩ := back
  exact ⟨a ++ b, ae ++ be, ar.append br, by simp [aa, ba]⟩

private theorem pointPath_keep {op : PointOperation} {base : Word} {s out : Arm64.State}
    (front : PointPath op base s out) (code : (pointProgram op base).CodeLoaded s.mem) :
    (pointProgram op base).CodeLoaded out.mem := by
  obtain ⟨_, _, ran, approved⟩ := front
  exact ran.keeps_code approved code

structure PointEntryPlacement (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  savePC : (pointSaved op s).pc = base + 32#64
  saveLive : (pointSaved op s).status = .Running
  argsPC : (pointTarget op s).pc = base + 40#64
  argsLive : (pointTarget op s).status = .Running
  leftPC : (pointLeft op s).pc = base + 136#64
  leftLive : (pointLeft op s).status = .Running
  snapshotsLive : (pointOperands op s).status = .Running

set_option maxRecDepth 8192 in
theorem pointEntry_replays (op : PointOperation) (base : Word) (s : Arm64.State)
    (placement : PointEntryPlacement op base s)
    (pc : s.pc = base) (code : (pointProgram op base).CodeLoaded s.mem) :
    PointPath op base s (pointOperands op s) := by
  have frames := pointFrames_decode op
  have snapshots := pointSnapshots_decode op
  obtain ⟨es, a⟩ := fragment_replay frames.1 (by simpa using pc) code placement.saveLive
  have saved : PointPath op base s (pointSaved op s) := ⟨pointSaveCode op, es, a, checkStraightLine_permitted frames.1⟩
  obtain ⟨fs, b⟩ := fragment_replay snapshots.1 placement.savePC (pointPath_keep saved code) placement.argsLive
  have args : PointPath op base (pointSaved op s) (pointTarget op s) := ⟨_, fs, b, checkStraightLine_permitted snapshots.1⟩
  have front := pointPath_trans saved args
  obtain ⟨gs, c⟩ := fragment_replay snapshots.2.1 placement.argsPC (pointPath_keep front code) placement.leftLive
  have left : PointPath op base (pointTarget op s) (pointLeft op s) := ⟨_, gs, c, checkStraightLine_permitted snapshots.2.1⟩
  have half := pointPath_trans front left
  cases op
  · have right := snapshots.2.2 rfl
    obtain ⟨hs, d⟩ := fragment_replay right placement.leftPC (pointPath_keep half code) placement.snapshotsLive
    exact pointPath_trans half ⟨_, hs, d, checkStraightLine_permitted right⟩
  · exact half

structure PointCorePlacement (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  entry : PointEntryPlacement op base s
  calls : ∀ i : Fin (pointCallList op).length, PointCallAccess op i base (pointFieldPrefix op s i.val)
  retPC : (pointWorked op s).pc = base + BitVec.ofNat 64 (pointRestoreOffset op)
  retText : (pointProgram op base).CodeLoaded (pointWorked op s).mem
  returned : (pointReturned op s).status = .Running

structure PointCoreExecution (op : PointOperation) (base : Word) (s : Arm64.State) : Prop where
  entry : PointPath op base s (pointOperands op s)
  calls : ∀ i : Fin (pointCallList op).length, PointCallPath op i base (pointFieldPrefix op s i.val)
  ret : PointPath op base (pointWorked op s) (pointReturned op s)

attribute [local irreducible] runDecoded pointFieldPrefix

set_option maxRecDepth 8192 in
theorem pointCore_replays (op : PointOperation) (base : Word) (s : Arm64.State)
    (placement : PointCorePlacement op base s)
    (pc : s.pc = base) (code : (pointProgram op base).CodeLoaded s.mem) :
    PointCoreExecution op base s := by
  have start := pointEntry_replays op base s placement.entry pc code
  have paths (i : Fin (pointCallList op).length) := pointCall_replays op i base (pointFieldPrefix op s i.val) (placement.calls i)
  have checked := (pointFrames_decode op).2
  obtain ⟨events, back⟩ := fragment_replay checked placement.retPC placement.retText placement.returned
  exact ⟨start, paths, ⟨_, events, back, checkStraightLine_permitted checked⟩⟩

end Crypto.Ed25519.PublicKey.ARM64
