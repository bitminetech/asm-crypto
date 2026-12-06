import Proofs.Ed25519PublicKey.X86PowerExecution
import Proofs.Ed25519Freeze.X86Path

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath MachineSeedCallView SeedCallPlacement seedCall machineSeedCall_replays)

abbrev EncodeAccess := MachineSeedAccess pointDecode encodeImage
abbrev EncodePath := MachineSeedPath pointDecode encodeImage

inductive EncodeCall where
  | power | affineX | affineY | freezeX | freezeY
  deriving DecidableEq

def EncodeCall.offset : EncodeCall → Nat
  | .power => 34 | .affineX => 50 | .affineY => 67 | .freezeX => 82 | .freezeY => 97
def EncodeCall.target : EncodeCall → Val
  | .power => 1312#64 | .affineX | .affineY => 1680#64 | .freezeX | .freezeY => 1536#64
def EncodeCall.args : EncodeCall → List Instr
  | .power => encodePowerArgs | .affineX => encodeXArgs | .affineY => encodeYArgs
  | .freezeX => encodeFreezeArgs 32 | .freezeY => encodeFreezeArgs 64

def EncodeCall.disp (call : EncodeCall) : Val := call.target - BitVec.ofNat 64 (call.offset + 5)

def encodeCallReady (call : EncodeCall) (s : Cpu) := run call.args s
def encodeCallEntry (call : EncodeCall) (s : Cpu) := step (seedCall call.disp) (encodeCallReady call s)

def encodeCallee (call : EncodeCall) (base : Val) (s : Cpu) : Cpu :=
  match call with
  | .power => powerReturned (base + call.target) s
  | .affineX | .affineY => execute (fieldOperations .mul) s
  | .freezeX | .freezeY => execute Crypto.Ed25519.Freeze.X86_64.program s

def encodeAfter (call : EncodeCall) (base : Val) (s : Cpu) :=
  encodeCallee call base (encodeCallEntry call s)

def freezeImage := Ed25519PublicKeyImage.X86_64.fe_freeze

structure FreezePlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  loaded : Crypto.Ed25519.Freeze.X86_64.loaded freezeImage base s
  running : s.ms = none
  grants : Crypto.Ed25519.Freeze.X86_64.Grants base authority s true
  wx : ∀ p, authority.executable p → ¬authority.writable p

def FreezePath (base : Val) (authority : Authority) (s out : Cpu) : Prop :=
  ∃ events, Crypto.Ed25519.Freeze.X86_64.Replay freezeImage base authority s
    Crypto.Ed25519.Freeze.X86_64.program events out

theorem freeze_replays {base authority s} (place : FreezePlacement base authority s) :
    FreezePath base authority s (execute Crypto.Ed25519.Freeze.X86_64.program s) := by
  have code : freezeImage = Crypto.Ed25519.Freeze.x86Instructions := fieldImages_checked.2.2.2
  have loaded := place.loaded
  rw [code] at loaded
  obtain ⟨_, _, path⟩ := Crypto.Ed25519.Freeze.X86_64.path place.pc loaded place.running place.grants place.wx
  unfold FreezePath
  rw [code]
  exact ⟨_, path.full⟩

def EncodeCalleePlacement (call : EncodeCall) (base : Val) (authority : Authority) (s : Cpu) : Prop :=
  match call with
  | .power => PowerPlacement (base + call.target) authority s
  | .affineX | .affineY => FieldPlacement .mul (base + call.target) authority s
  | .freezeX | .freezeY => FreezePlacement (base + call.target) authority s

def EncodeCalleeExecution (call : EncodeCall) (base : Val) (authority : Authority) (s : Cpu) : Prop :=
  match call with
  | .power => PowerExecution (base + call.target) authority s
  | .affineX | .affineY => FieldPath .mul (base + call.target) authority s (encodeCallee call base s)
  | .freezeX | .freezeY => FreezePath (base + call.target) authority s (encodeCallee call base s)

structure EncodeCallPlacement (call : EncodeCall) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  args : EncodeAccess base authority s call.args
  direct : SeedCallPlacement encodeImage base authority (encodeCallReady call s) call.offset call.disp
  callee : EncodeCalleePlacement call base authority (encodeCallEntry call s)

structure EncodeCallExecution (call : EncodeCall) (base : Val) (authority : Authority) (s : Cpu) : Prop where
  args : EncodePath base authority s (encodeCallReady call s)
  direct : MachineSeedCallView pointDecode encodeImage base authority (encodeCallReady call s)
    (encodeCallEntry call s) call.disp
  callee : EncodeCalleeExecution call base authority (encodeCallEntry call s)

set_option maxRecDepth 8192 in
private theorem encodeCall_image (call : EncodeCall) :
    Crypto.X86_64.FieldReplay.decodeAt pointDecode encodeImage call.offset = some (seedCall call.disp) := by
  cases call <;> decide +kernel

theorem encodeCall_replays {call base authority s} (place : EncodeCallPlacement call base authority s) :
    EncodeCallExecution call base authority s := by
  refine ⟨MachineSeedPath.fragment place.args, machineSeedCall_replays pointDecode encodeImage base authority
    _ call.offset call.disp (by cases call <;> decide) (encodeCall_image call) place.direct, ?_⟩
  have callee := place.callee
  cases call
  · exact power_replays callee
  · exact field_replays .mul _ _ _ callee
  · exact field_replays .mul _ _ _ callee
  · exact freeze_replays callee
  · exact freeze_replays callee

def encodeSaved (s : Cpu) := run encodeSave s
def encodePowered (base : Val) (s : Cpu) := encodeAfter .power base (encodeSaved s)
def encodeX (base : Val) (s : Cpu) := encodeAfter .affineX base (encodePowered base s)
def encodeY (base : Val) (s : Cpu) := encodeAfter .affineY base (encodeX base s)
def encodeFrozenX (base : Val) (s : Cpu) := encodeAfter .freezeX base (encodeY base s)
def encodeFrozenY (base : Val) (s : Cpu) := encodeAfter .freezeY base (encodeFrozenX base s)
def encodeStored (base : Val) (s : Cpu) := run encodeFinishCode (encodeFrozenY base s)
def encodeReturned (base : Val) (s : Cpu) := run encodeRestore (encodeStored base s)

structure EncodePlacement (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : EncodeAccess base authority s encodeSave
  power : EncodeCallPlacement .power base authority (encodeSaved s)
  affineX : EncodeCallPlacement .affineX base authority (encodePowered base s)
  affineY : EncodeCallPlacement .affineY base authority (encodeX base s)
  freezeX : EncodeCallPlacement .freezeX base authority (encodeY base s)
  freezeY : EncodeCallPlacement .freezeY base authority (encodeFrozenX base s)
  output : EncodeAccess base authority (encodeFrozenY base s) encodeFinishCode
  restore : EncodeAccess base authority (encodeStored base s) encodeRestore

structure EncodeExecution (base : Val) (authority : Authority) (s : Cpu) : Prop where
  save : EncodePath base authority s (encodeSaved s)
  power : EncodeCallExecution .power base authority (encodeSaved s)
  affineX : EncodeCallExecution .affineX base authority (encodePowered base s)
  affineY : EncodeCallExecution .affineY base authority (encodeX base s)
  freezeX : EncodeCallExecution .freezeX base authority (encodeY base s)
  freezeY : EncodeCallExecution .freezeY base authority (encodeFrozenX base s)
  ret : EncodePath base authority (encodeFrozenY base s) (encodeReturned base s)

attribute [local irreducible] run encodeAfter

theorem pointEncode_replays {base authority s} (place : EncodePlacement base authority s) :
    EncodeExecution base authority s :=
  ⟨MachineSeedPath.fragment place.save, encodeCall_replays place.power,
    encodeCall_replays place.affineX, encodeCall_replays place.affineY,
    encodeCall_replays place.freezeX, encodeCall_replays place.freezeY,
    (MachineSeedPath.fragment place.output).trans (MachineSeedPath.fragment place.restore)⟩

end Crypto.Ed25519.PublicKey.X86_64
