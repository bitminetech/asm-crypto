import Proofs.BlsCoreVerify.Decisions
import Proofs.BlsG2Uncompress.ARMInfinityBytes
import Proofs.BlsG1Uncompress.ARMInfinityBytes

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 2800000

namespace Crypto.BlsCoreVerify

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.BlsMillerLoop (Within Unchanged aligned_plus flip)
open EthLib.Cryptography.Bls.Signatures (DST)
open Crypto.BlsMillerLoop (Stack)
open Crypto.BlsHashToG2Point (Input Retained Footprint)
open Crypto.HMACSHA256 (stackRegion)

variable {l : Layout} {k : Stack} {r s : Region} {m n u : Arm64.Memory}
  {msg : Input l.hash l.msg} {dst : Input l.hash DST} {depth : Nat}
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion copyWords copied_outside words_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2 fp2_bytes_agree)
open Crypto.BlsPairingCheck (read_stored outside_store keep_word)
open Crypto.BlsSkToPk (install Literals)
open EthLib.Cryptography.Bls (G1 G2)
variable {p xy one : Word}
open Crypto.BlsG1Affine (decode)
open Crypto.BlsG1Double (readPoint)
variable {a : BlsG1Neg.Point} {sig : BlsG2Uncompress.Input} {code : Word}


open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)

def publicKey (l : Layout) (m : Arm64.Memory) := BlsG1Uncompress.ARM64.readMemoryBytes m l.point

theorem key_preserved (room : Space l k) (h : Effect l k m n) :
    publicKey l n = publicKey l m := by
  apply Vector.ext
  intro i hi
  simp only [publicKey,BlsG1Uncompress.ARM64.readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h.keep room.key_stable _
    (caller_region_contains_offset _ room.layout.key i hi)))

def wire (l : Layout) (m : Arm64.Memory) := readMemoryBytes m l.signature

theorem Effect.wire_eq (h : Effect l k m n) (room : Space l k) : wire l n = wire l m := by
  apply Vector.ext
  intro i hi
  simp only [wire,readMemoryBytes,Vector.getElem_ofFn]
  exact congrArg UInt8.ofBitVec (read8_of_cell _ (h.keep room.sig_stable _
    (caller_region_contains_offset _ room.layout.sig i hi)))

theorem Space.parse_output (h : Space l k) :
    (⟨l.r,288⟩ : Region).Valid ∧ l.r.toNat % 8 = 0 ∧
    (⟨l.r,288⟩ : Region).Disjoint l.sig := by
  refine ⟨h.layout.slot .signature,?_,fun p hit =>
    h.layout.sigWork p ⟨hit.2,h.layout.inside .signature p hit.1⟩⟩
  exact aligned_plus (n := 152) h.layout.workAligned (by decide)

#print axioms key_preserved
#print axioms Effect.wire_eq
#print axioms Space.parse_output

end Crypto.BlsCoreVerify
