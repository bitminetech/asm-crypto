import Proofs.KzgChallenge.X86CopyMemory
import Proofs.HMACSHA256.X86Setup

namespace Crypto.Kzg.Challenge.X86_64

open X86
open Crypto.HMACSHA256.X86_64 (decodeRange localAccesses LocalInstruction PermittedAccesses)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Baseline (Authority)

inductive Fragment where
  | entry | commitment | hashArgs | digestArgs | exit
  deriving DecidableEq

def Fragment.offset : Fragment → Nat
  | .entry => 0
  | .commitment => 108
  | .hashArgs => 118
  | .digestArgs => 133
  | .exit => 148

def Fragment.stop : Fragment → Nat
  | .entry => 106
  | .commitment => 116
  | .hashArgs => 128
  | .digestArgs => 143
  | .exit => 163

def Fragment.count : Fragment → Nat
  | .entry => 24
  | .commitment | .hashArgs | .digestArgs => 2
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
    decodeAt image.linked 128 = some (callInstruction (image.linked.shaOffset - 133)) := by
  cases image <;> decide +kernel

theorem digest_call_decoded (image : Image) :
    decodeAt image.linked 143 = some (callInstruction (image.linked.digestOffset - 148)) := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.X86_64
