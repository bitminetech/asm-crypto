import Proofs.KzgVerifyBlobKzgProofBatch.ARMValidationRun

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.ARM64 (PointSite)
open Arm64 (State)
open Crypto.BlsG1Uncompress.ARM64 (input inputBytes)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : State}


open EthLib.Cryptography.Kzg (Bytes48)



structure Decoder (r : PointRow) (p : Placement) (base k : Address) (b : Bytes48)
    (s : State) where
  start : Start r p base s
  valid : r.Valid
  stack : s.sp = k
  data : r.read s.mem = b
  site : PointSite (target base) (launch r.proof p base s)

variable {k : Address} {b : Bytes48} {t : State}


theorem Decoder.pair (h : Decoder r p base k b s) (g : Decoder r p base k b t) :
    ∃ args body u z, Stage r p base s args body u ∧ Stage r p base t args body z ∧
      u.readReg64 .x0 = Crypto.KzgValidateG1.status b ∧
      z.readReg64 .x0 = Crypto.KzgValidateG1.status b := by
  have hs := (h.start.bytes).trans h.data
  have gs := (g.start.bytes).trans g.data
  obtain ⟨args,body,u,z,_,one,two⟩ :=
    h.start.pair h.valid g.start (h.stack.trans g.stack.symm) h.site g.site (hs.trans gs.symm)
  have left : Stage r p base s args body u := .call h.start one
  have other : Stage r p base t args body z := .call g.start two
  exact ⟨args,body,u,z,left,other,
    left.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status h.data),
    other.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status g.data)⟩

#print axioms Decoder.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Validate
