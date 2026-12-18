import Proofs.BlsXmd.Code
import Proofs.HMACSHA256.X86Code

set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 16000000

namespace Crypto.BlsXmd.X86_64

open Crypto.HMACSHA256

inductive Image where
  | linuxProbe | linuxRunner | linuxShaProbe | linuxShaRunner | windowsProbe | windowsRunner | windowsShaProbe | windowsShaRunner | macosProbe | macosShaProbe
  deriving DecidableEq

def Image.artifact : Image → Profiles.Linked
  | .linuxProbe => Profiles.linux_x86_64_probe
  | .linuxRunner => Profiles.linux_x86_64_runner
  | .linuxShaProbe => Profiles.linux_x86_64_sha_probe
  | .linuxShaRunner => Profiles.linux_x86_64_sha_runner
  | .windowsProbe => Profiles.windows_x86_64_probe
  | .windowsRunner => Profiles.windows_x86_64_runner
  | .windowsShaProbe => Profiles.windows_x86_64_sha_probe
  | .windowsShaRunner => Profiles.windows_x86_64_sha_runner
  | .macosProbe => Profiles.macos_x86_64_probe
  | .macosShaProbe => Profiles.macos_x86_64_sha_probe

def routine (image : Image) : Routine := ⟨0, image.artifact.instructions⟩

def outer : Routine := ⟨0, Image.linuxProbe.artifact.publicInstructions⟩

open X86

open Crypto.X86_64 (ByteReader byte fields immediate)

/-- Extra encodings used by the XMD packet construction, XOR and length checks. -/
private def extra (bytes : Array UInt8) : ByteReader Op := do
  let first ← byte bytes
  if first == 0x76 then return .jcc .be (← immediate bytes 1)
  guard (0x40 ≤ first ∧ first ≤ 0x4f)
  let op ← byte bytes
  if op == 0x88 then
    let f ← fields bytes (first - 0x40)
    guard f.rm.isMem
    return .mov .b f.rm (.reg f.r)
  guard (first ≥ 0x48)
  if op == 0x05 then return .bin .add .q (.reg .rax) (.imm (← immediate bytes 4))
  let f ← fields bytes (first - 0x40)
  match op with
  | 0x29 => return .bin .sub .q f.rm (.reg f.r)
  | 0x2b => return .bin .sub .q (.reg f.r) f.rm
  | 0x33 => return .bin .xor .q (.reg f.r) f.rm
  | _ => failure

def decodeAt (r : Routine) (off : Nat) : Option Instr := do
  if let some i := Crypto.HMACSHA256.X86_64.decodeAt r off then return i
  let (op, finish) ← (extra r.image).run off
  guard (off < finish ∧ finish - off ≤ 15)
  return ⟨op,finish - off⟩

def decodeSite (routine : Routine) (offset : Nat) : Option (Nat × Flow) := do
  let instr ← decodeAt routine offset
  let target (disp : Val) := routine.offset + offset + instr.len + disp.toInt
  let flow ← match instr.op with
    | .jmp (.rel d) => some (.jump (target d))
    | .jcc _ d => some (.branch (target d))
    | .call (.rel d) => some (.call (target d))
    | .ret => some .ret
    | .repstrop .. => some .repeat
    | .mov .. | .lea .. | .push .. | .pop .. | .bin .. | .un .. | .cmov .. | .shift .. => some .next
    | _ => none
  return (instr.len, flow)

theorem placements (image : Image) :
    image.artifact.publicEntry = image.artifact.entry + 6336 ∧
    image.artifact.domainDelta = 48456 ∧
    image.artifact.publicInstructions = outer.image ∧
    image.artifact.fetchSuffix = Image.linuxProbe.artifact.fetchSuffix ∧
    image.artifact.publicSuffix = Image.linuxProbe.artifact.publicSuffix := by
  cases image <;> decide +kernel

theorem outer_layout :
    checkedEntry outer (decodeSite outer) [(58, -6336)] [77, 97, 117] = true := by decide +kernel

theorem exact_layout (image : Image) :
    checkedLayout (routine image) (decodeSite (routine image))
      [(123, image.artifact.shaDelta), (313, image.artifact.shaDelta), (471, image.artifact.shaDelta)] 611 = true := by
  cases image <;> decide +kernel

#print axioms placements
#print axioms outer_layout
#print axioms exact_layout

end Crypto.BlsXmd.X86_64
