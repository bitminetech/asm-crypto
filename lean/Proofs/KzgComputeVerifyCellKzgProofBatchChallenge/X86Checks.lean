import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PointLink
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86CallSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Index
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : Cpu}

theorem Working.call {len : Nat} {input output : Address} (a : Working s b q k)
    (h : CallSetup s u len input output) :
    Working u b q k ∧ cursor u .cell = cursor s .cell := by
  obtain ⟨frame,m,n,cur⟩ := a.keep_locals h.stack (by rw [h.unchanged];exact fun _ _ => rfl)
  exact ⟨⟨a.ready,by rw [h.unchanged];exact a.payload,by rw [h.unchanged];exact a.table,
    h.saved0.trans a.commitments,h.saved1.trans a.commitmentIndices,h.saved2.trans a.cellIndices,
    h.saved3.trans a.cells,h.saved4.trans a.proofs,h.saved5.trans a.dest,
    m,n,h.live,frame⟩,cur⟩

theorem Compared.indices_args (a : Compared s u b q .index q.n) :
    let w := execute indicesArgs u
    CallSetup u w 8 b.cellIndices.data (u.regs.get .rsp + 8#64) ∧
    Working w b q q.m := by
  have d := a.head.data
  have h := indicesArgs_effect u b d.live d.cellIndices
  exact ⟨h,(d.call h).1⟩

theorem Compared.parse_args {i : Fin q.n} {base : Address} (a : Compared s u b q .cell i.val)
    (pc : u.rip = base + 381#64) :
    let w := execute parseArgs u
    CallSetup u w 24 (b.cells.item 2048 i.val).base
      (base + BitVec.ofInt 64 x86CountDelta) ∧
    w.regs.get .rdx = b.values.base ∧
    Working w b q q.m ∧ cursor w .cell = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨h,out⟩ := parseArgs_effect u b base i.val d.live d.dest d.cells a.index pc
  obtain ⟨state,pos⟩ := d.call h
  exact ⟨h,out,state,pos.trans a.head.position⟩

theorem Compared.index_check {i : Fin q.n} (a : Compared s u b q .index i.val)
    (target : canonical (u.rip + 302#64) = true) :
    let w := execute (readIndex ++ indexBad) u
    w.rip = u.rip + (if q.commitmentIndices[i.val].toNat < q.m then 15#64 else 302#64) ∧
    Unchanged u w ∧ Working w b q q.m ∧ cursor w .index = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  obtain ⟨pc,mem,live,_, keep⟩ := index_effect u b q i d.ready.toValid d.payload
    d.live target d.commitmentIndices a.head.position d.m
  dsimp only
  obtain ⟨frame,m,n,_⟩ := d.keep_locals (keep .rsp (by decide)) (by rw [mem];exact fun _ _ => rfl)
  refine ⟨pc,⟨mem,keep .rsp (by decide),live⟩,⟨d.ready,by rw [mem];exact d.payload,by rw [mem];exact d.table,
    (keep .rbx (by decide)).trans d.commitments,
    (keep .rbp (by decide)).trans d.commitmentIndices,
    (keep .r12 (by decide)).trans d.cellIndices,
    (keep .r13 (by decide)).trans d.cells,
    (keep .r14 (by decide)).trans d.proofs,
    (keep .r15 (by decide)).trans d.dest,
    m,n,live,frame⟩,?_⟩
  exact (keep .rax (by decide)).trans a.head.position

#print axioms Compared.indices_args
#print axioms Compared.parse_args
#print axioms Compared.index_check
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
