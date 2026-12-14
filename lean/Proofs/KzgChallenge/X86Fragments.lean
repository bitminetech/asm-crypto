import Proofs.KzgChallenge.X86CopyMemory
import Proofs.HMACSHA256.X86Setup

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (decodeRange localAccesses LocalInstruction PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (Authority)

inductive Fragment where
  | capacity | entry | commitment | hashArgs | digestArgs | success | short | exit
  deriving DecidableEq

def Fragment.offset : Fragment → Nat
  | .capacity => 14
  | .entry => 27
  | .commitment => 122
  | .hashArgs => 132
  | .digestArgs => 147
  | .success => 162
  | .short => 164
  | .exit => 169

def Fragment.stop : Fragment → Nat
  | .capacity => 27
  | .entry => 120
  | .commitment => 130
  | .hashArgs => 142
  | .digestArgs => 157
  | .success => 164
  | .short => 169
  | .exit => 184

def Fragment.count : Fragment → Nat
  | .capacity => 2
  | .entry => 17
  | .commitment | .hashArgs | .digestArgs => 2
  | .success => 1
  | .short => 1
  | .exit => 8

def decodedFragment (f : Fragment) : List Instr :=
  (decodeRange (routine Image.linuxProbe.linked) f.offset f.count).getD []

theorem fragment_decoded (image : Image) (f : Fragment) :
    decodeRange (routine image.linked) f.offset f.count = some (decodedFragment f) := by
  cases image <;> cases f <;> decide +kernel

theorem fragment_span (f : Fragment) :
    (decodedFragment f).length = f.count ∧
      (decodedFragment f).foldl (fun n i => n + i.len) f.offset = f.stop := by
  cases f <;> decide +kernel

def callInstruction (disp : Int) : Instr := ⟨.call (.rel (BitVec.ofInt 64 disp)), 5⟩

theorem hash_call_decoded (image : Image) :
    decodeAt image.linked 142 = some (callInstruction (image.linked.shaOffset - 147)) := by
  cases image <;> decide +kernel

theorem digest_call_decoded (image : Image) :
    decodeAt image.linked 157 = some (callInstruction (image.linked.digestOffset - 162)) := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.X86_64
