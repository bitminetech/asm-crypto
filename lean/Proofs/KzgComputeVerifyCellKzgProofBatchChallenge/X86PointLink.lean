import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Compare
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86PointSetup
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Region)
variable {b : Buffers} {q : Request} {p : Phase} {k : Nat}
variable {s u w : Cpu}

theorem Working.keep_locals (a : Working s b q k) (sp : u.regs.get .rsp = s.regs.get .rsp)
    (kept : Same (byteView s.mem) (byteView u.mem) (locals s)) :
    LocalFrame u b ∧ u.mem.readSize .q (u.regs.get .rsp) = BitVec.ofNat 64 q.m ∧
    u.mem.readSize .q (u.regs.get .rsp + 8#64) = BitVec.ofNat 64 q.n ∧
    u.mem.readSize .q (u.regs.get .rsp + 16#64) = s.mem.readSize .q (s.regs.get .rsp + 16#64) := by
  have eq : locals u = locals s := by unfold locals;rw [sp]
  refine ⟨?_,?_,?_,?_⟩
  · constructor <;> rw [eq]
    · exact a.frame.valid
    · exact a.frame.apart
    · exact a.frame.inputs
  · refine Eq.trans ?_ a.m
    rw [sp,byteView_read64,byteView_read64 s.mem]
    exact kept.first a.frame.valid (by change 8 ≤ 24;decide)
  · refine Eq.trans ?_ a.n
    rw [sp,byteView_read64,byteView_read64 s.mem]
    exact kept.word a.frame.valid 8 (by change 8+8 ≤ 24;decide)
  · rw [sp,byteView_read64,byteView_read64 s.mem]
    exact kept.word a.frame.valid 16 (by change 16+8 ≤ 24;decide)

theorem Working.slot_away (a : Working s b q k) (i : Fin q.m) :
    Same (byteView s.mem) (b.insert q.m i.val (byteView s.mem)) (locals s) := by
  obtain ⟨valid,part⟩ := a.ready.slot i
  have inside := (a.ready.inside (b.table q.m) (by simp)).2
  exact write_away _ _ _ valid fun x hit => a.frame.apart x ⟨inside x (part x hit.1),hit.2⟩

theorem Working.point {item : ListBuffer} {i len next : Nat} {m : Arm64.Memory}
    (a : Working s b q k) (setup : PointSetup s u b item i len m)
    (raw : b.Payload q m) (built : b.Built q m next)
    (keep : Same (byteView s.mem) m (locals s)) :
    Working u b q next ∧ (∀ phase : Phase, phase ≠ .index → cursor u phase = cursor s phase) := by
  rw [← setup.written] at keep
  obtain ⟨frame,m,n,cur⟩ := a.keep_locals setup.stack keep
  rw [← setup.written] at raw built
  refine ⟨⟨a.ready,raw,built,
    setup.saved0.trans a.commitments,
    setup.saved1.trans a.commitmentIndices,
    setup.saved2.trans a.cellIndices,
    setup.saved3.trans a.cells,
    setup.saved4.trans a.proofs,
    setup.saved5.trans a.dest,
    m,n,setup.live,frame⟩,?_⟩
  intro phase ne
  cases phase <;> first | exact cur | exact False.elim (ne rfl)

theorem Compared.commit_args {i : Fin q.m} (a : Compared s u b q .commit i.val) :
    let w := execute commitArgs u
    PointSetup u w b b.commitments i.val 19 (b.insert q.m i.val (byteView u.mem)) ∧
    Working w b q (i.val+1) ∧ cursor w .commit = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := commitArgs_effect u b q i.val d.live
    d.commitments d.dest a.index
  obtain ⟨raw,head⟩ := d.ready.inserted d.payload (show b.Built q _ i.val from d.table) i.isLt
  obtain ⟨data,cur⟩ := d.point (next := i.val+1) setup raw head (d.slot_away i)
  exact ⟨setup,data,(cur .commit (by decide)).trans a.head.position⟩

theorem Compared.proof_args {i : Fin q.n} (a : Compared s u b q .proof i.val) :
    let w := execute proofArgs u
    PointSetup u w b b.proofs i.val 11 (byteView u.mem) ∧
    Working w b q q.m ∧ cursor w .proof = BitVec.ofNat 64 i.val := by
  have d := a.head.data
  have setup := proofArgs_effect u b i.val d.live
    d.proofs d.dest a.index
  obtain ⟨data,cur⟩ := d.point (next := q.m) setup d.payload d.table (fun _ _ => rfl)
  exact ⟨setup,data,(cur .proof (by decide)).trans a.head.position⟩

#print axioms Compared.commit_args
#print axioms Compared.proof_args
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
