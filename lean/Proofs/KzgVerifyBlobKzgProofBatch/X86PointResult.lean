import Proofs.KzgVerifyBlobKzgProofBatch.X86PointPair
import Proofs.KzgVerifyBlobKzgProofBatch.PointResult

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

theorem Start.bytes (h : Start r p base adx auth s) (v : r.Valid)
    (away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input) :
    callerEncoded (launch r.proof p base s) = r.read (Crypto.X86_64.byteView s.mem) := by
  obtain ⟨_,entry,_,mem⟩ := h.enter
  unfold callerEncoded PointRow.read
  rw [entry.inp,mem,Crypto.X86_64.byteView_write64,← read_word_bytes]
  have eq := words_of_same_cells r.source v.source_info.1 (by exact Nat.le_refl 48)
    (fun a hit => BlsPairingCheck.outside_store (Crypto.X86_64.byteView s.mem) (link r base)
      h.frame.linkValid a (fun bad => away a ⟨bad,v.source_info.2.2 a hit⟩))
  rw [eq]

theorem Segment.value {args body} (walk : Segment r p base adx auth s args body u) (h : Start r p base adx auth s) (v : r.Valid)
    (away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input) :
    PointResult (r.read (Crypto.X86_64.byteView s.mem)) r.output.base (Crypto.X86_64.byteView u.mem) (u.regs.get .rax) := by
  have entry := h.enter.2.1
  rw [← h.bytes v away]
  refine ⟨walk.result.status,?_⟩
  rw [← entry.out]
  exact walk.result.success

theorem Segment.rejected {args body} {v : Input} {a : Batch}
    (walk : Segment r p base adx auth s args body u) (h : Start r p base adx auth s) (valid : r.Valid)
    (away : (⟨sp s - 8#64,8⟩ : Region).Disjoint r.input)
    (bad : Failed v r.index a r.check) (data : r.read (Crypto.X86_64.byteView s.mem) = PointRow.encoded bad) :
    u.rip = base + BitVec.ofNat 64 (x86Failure r.check).pc ∧
    u.regs.get .rax = r.check.raw ∧ reference v = (r.check.code,none) := by
  have value := walk.value h valid away
  rw [data] at value
  refine ⟨walk.pc.trans ?_,PointRow.failure bad value⟩
  cases eq : r.proof <;> simp [link,PointRow.check,eq,x86Failure]

#print axioms Start.bytes
#print axioms Segment.value
#print axioms Segment.rejected
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Validate
