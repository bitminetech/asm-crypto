import Proofs.KzgChallenge.RISCVDecode
import Proofs.KzgChallenge.RISCVCopy

namespace Crypto.Kzg.Challenge.RISCV64

open Crypto.Poly1305.RISCV64 (Op decodeChunk)
open Crypto.RISCV64 (Addr)

inductive Fragment where
  | entry | blob | toCommitment | commitment | hashArgs | digestArgs | exit
  deriving DecidableEq

def Fragment.index : Fragment → Nat
  | .entry => 0
  | .blob => 39
  | .toCommitment => 45
  | .commitment => 47
  | .hashArgs => 53
  | .digestArgs => 58
  | .exit => 63

def Fragment.offset : Fragment → Nat
  | .entry => 0
  | .blob => 112
  | .toCommitment => 128
  | .commitment => 134
  | .hashArgs => 150
  | .digestArgs => 168
  | .exit => 186

def Fragment.count : Fragment → Nat
  | .entry => 39
  | .blob | .commitment => 6
  | .toCommitment => 2
  | .hashArgs | .digestArgs => 4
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
    decodeAt image.linked 164 =
      some (.core (.core (.jal 1#5 (BitVec.ofInt 64 (image.linked.shaOffset - 164))))) := by
  cases image <;> decide +kernel

theorem digest_call_decoded (image : Image) :
    decodeAt image.linked 182 =
      some (.core (.core (.jal 1#5 (BitVec.ofInt 64 (image.linked.digestOffset - 182))))) := by
  cases image <;> decide +kernel

end Crypto.Kzg.Challenge.RISCV64
