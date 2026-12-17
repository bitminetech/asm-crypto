import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexHistory
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86DigestAdmission
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority CallAccess)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_region_read)
namespace IndexMark

variable {b : Buffers} {q : Request} {base : Address} {stk : Region} {fixed : Region → Prop}

theorem protected_item (v : b.Valid q) (i : Fin q.n) (p : Address)
    (hit : (b.commitmentIndices.item 8 i.val).Contains p) :
    (ownership b stk fixed).protected p :=
  .inl (.inl ⟨_,by simp [Buffers.shared],v.commitmentIndices.item_inside i.isLt p hit⟩)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.Kzg.CellChallenge.X86_64.Guard (Read)

theorem grants {s : Cpu} {auth : Authority} (rights : AccessRights b stk fixed auth)
    (st : ∀ p, (locals s).Contains p → stk.Contains p)
    (j : IndexMark q) (a : j.enabled b s) : Grants auth j.block.code s := by
  cases j with
  | test k =>
    change AtHead s b q .index k at a
    have live := a.data.live
    have localGrant : Read auth (s.regs.get .rsp + 8#64) := by
      simpa [locals] using rights.word a.data.frame.valid
        (fun p hit => .inr (.inl (st p hit))) 8 (by change _ ≤ 24;decide)
    rw [block,Block.code,indexTest_bytes,indexExit_bytes]
    simp (config := {decide := true}) [Grants,indexTestOps,indexExitOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes]
    exact localGrant
  | check i =>
    change AtHead s b q .index i.val at a
    have ptr := a.data.commitmentIndices
    have cur : s.regs.get .rax = BitVec.ofNat 64 i.val := a.position
    have address : b.commitmentIndices.data + BitVec.ofNat 64 i.val * 8#64 =
        (b.commitmentIndices.item 8 i.val).base :=
      (BitVec.add_comm _ _).trans (b.commitmentIndices.scaled _ _)
    have live := a.data.live
    have item : Read auth (b.commitmentIndices.item 8 i.val).base := by
      simpa using rights.word (a.data.ready.commitmentIndices.validItem i.isLt)
        (protected_item a.data.ready.toValid i) 0 (by change _ ≤ 8;decide)
    have localGrant : Read auth (s.regs.get .rsp) := by
      simpa [locals] using rights.word a.data.frame.valid
        (fun p hit => .inr (.inl (st p hit))) 0 (by change _ ≤ 24;decide)
    rw [block,Block.code,readIndex_bytes,indexBad_bytes]
    simp (config := {decide := true}) [Grants,readIndexOps,indexBadOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess,
      fromReg,Ea.addr,Ea.offset,Size.bytes,Scale.toVal,step,Cpu.stopped,live,Cpu.setReg,Cpu.writeOperand,Value.writeView_q,Regs.get_set_ne,ptr,cur,address]
    exact ⟨item,localGrant⟩
  | back i =>
    rw [block,Block.code,indexNext_bytes,indexBack_bytes]
    simp (config := {decide := true}) [Grants,indexNextOps,indexBackOps,localAccesses,
      Crypto.HMACSHA256.X86_64.localAccesses,Crypto.X86_64.dataAccesses,Crypto.X86_64.operandAccess]

#print axioms grants
end IndexMark
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
