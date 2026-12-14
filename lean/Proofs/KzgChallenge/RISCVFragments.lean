import Proofs.KzgChallenge.RISCVDecode
import Proofs.KzgChallenge.RISCVCopy

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr)

inductive Fragment where
  | save | capacity | entry | blob | toCommitment | commitment | hashArgs | digestArgs | success | short | exit
  deriving DecidableEq

def Fragment.index : Fragment → Nat
  | .save => 0
  | .capacity => 14
  | .entry => 18
  | .blob => 43
  | .toCommitment => 49
  | .commitment => 51
  | .hashArgs => 57
  | .digestArgs => 62
  | .success => 67
  | .short => 68
  | .exit => 69

def Fragment.offset : Fragment → Nat
  | .save => 0
  | .capacity => 28
  | .entry => 44
  | .blob => 130
  | .toCommitment => 146
  | .commitment => 152
  | .hashArgs => 168
  | .digestArgs => 186
  | .success => 204
  | .short => 206
  | .exit => 208

def Fragment.count : Fragment → Nat
  | .save => 14
  | .capacity => 4
  | .entry => 25
  | .blob | .commitment => 6
  | .toCommitment => 2
  | .hashArgs | .digestArgs => 4
  | .success => 1
  | .short => 1
  | .exit => 15

def fragmentChunks (image : Image) (f : Fragment) : List (Array UInt8) :=
  (image.chunks.drop f.index).take f.count

def decodeFragment (image : Image) (f : Fragment) : Option (List Op) :=
  (fragmentChunks image f).mapM decodeChunk

theorem fragment_slice (image : Image) (f : Fragment) :
    (image.chunks.take f.index).foldl (fun n bytes => n + bytes.size) 0 = f.offset ∧
      (fragmentChunks image f).length = f.count := by
  cases image <;> cases f <;> decide +kernel

theorem hash_call_decoded (image : Image) :
    decodeAt image.linked 182 =
      some (.core (.core (.jal 1#5 (BitVec.ofInt 64 (image.linked.shaOffset - 182))))) := by
  cases image <;> decide +kernel

theorem digest_call_decoded (image : Image) :
    decodeAt image.linked 200 =
      some (.core (.core (.jal 1#5 (BitVec.ofInt 64 (image.linked.digestOffset - 200))))) := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.RISCV64
