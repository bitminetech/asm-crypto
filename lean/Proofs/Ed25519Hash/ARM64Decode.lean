import Proofs.Ed25519Hash.ARM64Image
import Proofs.Poly1305.ARM64Replay
import Proofs.Ed25519PointEncode.ARM64FPCRCode

namespace Crypto.Ed25519.Hash.ARM64

open Crypto.Poly1305.ARM64 (decodeAt routineImage)
open Crypto.Ed25519.PointEncode.ARM64 (allFetchesScalar allFetchesScalar_usesCode scalarFPCRNeutral scalarOfFetch)

inductive LinkProfile where
  | unix
  | windowsBaseline
  | windowsSha

def image : LinkProfile → Array (Array UInt8)
  | .unix => unixImage
  | .windowsBaseline => windowsBaselineImage
  | .windowsSha => windowsShaImage

def shaBaseOffset : LinkProfile → BitVec 64
  | .unix => -3344#64
  | .windowsBaseline => 24192#64
  | .windowsSha => 24256#64

def linkedProgram (profile : LinkProfile) := routineImage (image profile).toList

theorem decoded_widths (profile : LinkProfile) :
    (List.range (image profile).size).all (fun i => (decodeAt (linkedProgram profile) (4 * i)).isSome) = true := by
  cases profile <;> decide +kernel

theorem call_sites (profile : LinkProfile) :
    decodeAt (linkedProgram profile) 68 = some (.bl (shaBaseOffset profile + 112#64 - 68#64)) ∧
    decodeAt (linkedProgram profile) 80 = some (.bl (shaBaseOffset profile + 160#64 - 80#64)) ∧
    decodeAt (linkedProgram profile) 92 = some (.bl (shaBaseOffset profile + 160#64 - 92#64)) ∧
    decodeAt (linkedProgram profile) 104 = some (.bl (shaBaseOffset profile + 464#64 - 104#64)) := by
  cases profile <;> decide +kernel

theorem wrapperAllScalar (profile : LinkProfile) (base : BitVec 64) :
    allFetchesScalar (linkedProgram profile base) = true := by
  rw [allFetchesScalar_usesCode (linkedProgram profile base) (linkedProgram profile 0#64) rfl]
  cases profile <;> decide +kernel

theorem wrapperScalarOfFetch {profile : LinkProfile} {base pc : BitVec 64}
    {op : Arm64.Instr} (fetch : (linkedProgram profile base).fetch pc = some op) :
    scalarFPCRNeutral op = true := scalarOfFetch (wrapperAllScalar profile base) fetch

end Crypto.Ed25519.Hash.ARM64
