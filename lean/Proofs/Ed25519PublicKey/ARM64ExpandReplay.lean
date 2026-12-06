import Proofs.Ed25519PublicKey.ARM64ExpandPrune
import Proofs.SHA512Block.ARM64SeedWrapperReference

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported (runDecoded address_delta instructionObservation loaded_fetch_of_fetch)
open Crypto.Poly1305.ARM64 (Replay checkStraightLine checkStraightLine_permitted fragment_replay localInstruction)
open Crypto.SHA512Block.ARM64 (WrapperPlacement SeedWrapperPath SeedFrameGrants SeedFrameReturn SeedFrameRestored
  seedWrapperProgram wrapperReturned wrapperReturning seedFrame_leave)
open Crypto.Reference.SHA512Block (Word)

def expandSaved (s : Arm64.State) := runDecoded expandSave s
def expandHeader (s : Arm64.State) := runDecoded expandDescriptorHeader (expandSaved s)
def expandPayload (s : Arm64.State) := runDecoded expandDescriptorPayload (expandHeader s)
def expandCallSite (s : Arm64.State) := runDecoded expandHashArgs (expandPayload s)
def expandSHAEntry (windows : Bool) (s : Arm64.State) := runDecoded [expandCall windows] (expandCallSite s)
def expandDigest (windows : Bool) (s : Arm64.State) := wrapperReturned (expandSHAEntry windows s)
def expandClamped (windows : Bool) (s : Arm64.State) := runDecoded expandClamp (expandDigest windows s)
def expandReturned (windows : Bool) (s : Arm64.State) := runDecoded expandRestore (expandClamped windows s)

def ExpandPath (windows : Bool) (base : Word) (s out : Arm64.State) : Prop :=
  ∃ code events, Replay (expandProgram windows base) s code events out ∧ code.all localInstruction = true

theorem ExpandPath.fragment {windows : Bool} {base : Word} {s : Arm64.State} {off : Nat} {code : List Arm64.Instr}
    (checked : checkStraightLine (expandProgram windows) off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (loaded : (expandProgram windows base).CodeLoaded s.mem)
    (done : (runDecoded code s).status = .Running) : ExpandPath windows base s (runDecoded code s) := by
  obtain ⟨events, replay⟩ := fragment_replay checked pc loaded done
  exact ⟨code, events, replay, checkStraightLine_permitted checked⟩

theorem ExpandPath.trans {windows : Bool} {base : Word} {s mid out : Arm64.State}
    (before : ExpandPath windows base s mid) (after : ExpandPath windows base mid out) :
    ExpandPath windows base s out := by
  obtain ⟨a, ae, ar, okA⟩ := before
  obtain ⟨b, be, br, okB⟩ := after
  exact ⟨a ++ b, ae ++ be, ar.append br, by simp [okA, okB]⟩

theorem ExpandPath.keepCode {windows : Bool} {base : Word} {s out : Arm64.State}
    (path : ExpandPath windows base s out) (code : (expandProgram windows base).CodeLoaded s.mem) :
    (expandProgram windows base).CodeLoaded out.mem := by
  obtain ⟨_, _, replay, allowed⟩ := path
  exact replay.keeps_code allowed code

structure SHACallView (windows : Bool) (base : Word) (s out : Arm64.State) : Prop where
  target : out.pc = base + expandHashOffset windows
  link : out.readReg64 .lr = base + 96#64
  memory : out.mem = s.mem
  live : out.status = s.status

theorem expandCall_effect (windows : Bool) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + 92#64) : SHACallView windows base s (runDecoded [expandCall windows] s) := by
  cases windows <;> constructor <;>
    simp (config := {decide := true}) [expandCall, expandHashOffset, runDecoded, Arm64.execInstWithSvc,
      Arm64.State.writeReg64, Arm64.State.readReg64, Arm64.State.setPC, Arm64.RegFile.read,
      Arm64.RegFile.write, pc, BitVec.add_assoc, BitVec.sub_eq_add_neg]

theorem expandCall_replays (windows : Bool) (base : Word) (s : Arm64.State)
    (pc : s.pc = base + 92#64) (loaded : (expandProgram windows base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    Replay (expandProgram windows base) s [expandCall windows] [instructionObservation (expandCall windows) s]
      (runDecoded [expandCall windows] s) ∧ SHACallView windows base s (runDecoded [expandCall windows] s) := by
  have off : (s.pc - base).toNat = 92 := by rw [pc, address_delta]; rfl
  have fetch : (expandProgram windows base).fetch s.pc = some (expandCall windows) := by
    change ((expandProgram windows base).readWordOff (s.pc - base).toNat).bind Arm64.decode = _
    rw [off]
    exact (expand_decodes windows).2.2.2.2.1
  have view := expandCall_effect windows base s pc
  exact ⟨.step live fetch (loaded_fetch_of_fetch loaded fetch) (.nil _ (view.live.trans live)), view⟩

end Crypto.Ed25519.PublicKey.ARM64
