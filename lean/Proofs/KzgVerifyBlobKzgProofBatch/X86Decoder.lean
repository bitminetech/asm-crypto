import Proofs.KzgVerifyBlobKzgProofBatch.X86ValidationRun

set_option autoImplicit false
set_option maxRecDepth 56000
set_option maxHeartbeats 4600000

namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
open Crypto.Baseline (Address Region Authority)
open PointArgs
open Crypto.Kzg.VerifyBlobKzgProof.X86_64 (PointSite)
open X86
open Crypto.BlsG1Uncompress.X86_64 (callerInput callerEncoded)

open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Kzg.VerifyBlobKzgProof (PointResult)
open Crypto.BlsG1Uncompress.ARM64 (read_word_bytes words_of_same_cells)

variable {r : PointRow} {base : Address} {p : Placement} {s u : Cpu} {adx : Bool} {auth : Authority}


open EthLib.Cryptography.Kzg (Bytes48)



structure Decoder (r : PointRow) (p : Placement) (base k : Address) (b : Bytes48)
    (adx : Bool) (auth : Authority) (s : Cpu) where
  start : Start r p base adx auth s
  valid : r.Valid
  stack : s.regs.get .rsp = k
  data : r.read (Crypto.X86_64.byteView s.mem) = b
  site : PointSite adx (target base) (launch r.proof p base s) auth
  input : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input
  scratch : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.scratch

variable {k : Address} {b : Bytes48} {t : Cpu} {right : Authority}


theorem Decoder.pair (h : Decoder r p base k b adx auth s) (g : Decoder r p base k b adx right t) :
    ∃ args body u z, Stage r p base adx auth s args body u ∧ Stage r p base adx right t args body z ∧
      u.regs.get .rax = Crypto.KzgValidateG1.status b ∧
      z.regs.get .rax = Crypto.KzgValidateG1.status b := by
  have hs := (h.start.bytes h.valid h.input).trans h.data
  have gs := (g.start.bytes g.valid g.input).trans g.data
  obtain ⟨args,body,u,z,_,one,two⟩ :=
    h.start.pair h.valid g.start (h.stack.trans g.stack.symm) h.site g.site (hs.trans gs.symm)
  have left : Stage r p base adx auth s args body u := .call h.start h.valid h.input h.scratch one
  have other : Stage r p base adx right t args body z := .call g.start g.valid g.input g.scratch two
  exact ⟨args,body,u,z,left,other,
    left.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status h.data),
    other.post.2.1.1.trans (congrArg Crypto.KzgValidateG1.status g.data)⟩

#print axioms Decoder.pair
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
