import Proofs.KzgVerifyCellKzgProofBatch.RISCVDigestResume
import Proofs.BlsHashToG2Point.RISCVRecover
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 20000

namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
open Crypto.Kzg.CellChallenge.RISCV64

open Crypto.Baseline Crypto.RISCV64.SailPort
open Crypto.RISCV64 (Addr Reg CPU Access BorrowAgreement MemorySchedule TimingProfile memoryEvent accessTrace callCode)
open Crypto.Poly1305.RISCV64 (Op Replay)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.RISCV64 (readLimbs)
open Crypto.Kzg.FrFromDigest.RISCV64 (encode)


open Crypto.Kzg.ComputeChallenge (Delegated)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem view_mem restricted_read restricted_write)
open Crypto.Kzg.ComputeCells.RISCV64 (Readable)

variable {outer : BorrowScope}


open Crypto.BlsHashToG2Point.RISCV64.Stages (recover exclusive_cell)
variable {image : Image} {base : Addr}

structure Mounted (c : FullInvocation image base) (outer : BorrowScope) (source : CPU)
    (events : List (List Access)) (serial : CPU) : Prop where
  trace : Trace c events
  result : Result c (view c.toInvocation.scope serial)
  keeps : ∀ p, ¬c.toInvocation.scope.exclusive p → serial.mem.cells p = source.mem.cells p
  permissions : serial.mem.perm = source.mem.perm
  run : ∀ env : Ambient c outer, env.source = source →
    ∃ actual, WideExecution env events actual ∧ BorrowAgreement outer.protected serial actual.1

theorem mount {c : FullInvocation image base} (env : Ambient c outer) :
    ∃ events serial, Mounted c outer env.source events serial := by
  obtain ⟨workspace, head, path, built⟩ := reconstruct_transcript c.toInvocation
  obtain ⟨inner, hashed, edgeSHA, sha, hash⟩ := linked_hash built path
  obtain ⟨entry, mid, product, before, edge, start, body, tail, digest⟩ := linked_digest c built hash path
  obtain ⟨out, returned, epilogue, done⟩ := finish built hash digest path
  obtain ⟨_,_,⟨serial,seen,off,_⟩,frame⟩ := resume env path hash digest epilogue
  refine ⟨(head ++ edgeSHA) ++ sha ++ edge ++ start ++ body ++ tail ++ returned,serial,
    ⟨workspace,inner,hashed,entry,mid,product,before,out,head,edgeSHA,sha,edge,start,body,tail,
      returned,path,built,hash,digest,epilogue,rfl⟩,seen ▸ done,off,?_,?_⟩
  · funext p
    by_cases w : c.toInvocation.scope.exclusive p
    · have same := frame.permissions p
      rw [seen,env.seen,Arm64.Memory.perm,exclusive_cell serial p w,
        Arm64.Memory.perm,exclusive_cell env.source p w] at same
      exact same
    · rw [Arm64.Memory.perm,off p w]
      rfl
  · intro other eq
    obtain ⟨actual,scheduled,⟨serial',seen',off',agree⟩,_⟩ := resume other path hash digest epilogue
    rw [eq] at off'
    have same := recover (seen.symm.trans seen') off off'
    exact ⟨actual,⟨inner,_,sha,edge,start,body,tail,returned,scheduled,rfl⟩,same.symm ▸ agree⟩

#print axioms mount
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Digest
