import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86IndexReturn
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region)
variable {s u v w z t : Cpu} {b : Buffers} {q : Request} {base : Address}
    {stk : Region} {fixed : Region → Prop}

theorem Working.indices_args (d : Working s b q q.m) (pos : Located base .indicesArgs s) :
    let v := execute indicesArgs s
    Path base s [(.indicesArgs,s)] v ∧ AtCall base .indices v ∧
    CallSetup s v 8 b.cellIndices.data (s.regs.get .rsp + 8#64) ∧ Working v b q q.m := by
  have h := indicesArgs_effect s b d.live d.cellIndices
  refine ⟨Walk.one pos,?_,h,(d.call h).1⟩
  unfold Located at pos
  unfold AtCall
  rw [h.pc,pos,BitVec.add_assoc]
  rfl

theorem IndexMark.Finished.bad {i : Fin q.n} (h : Finished base b q stk fixed s (some i) u)
    (points : Scanned q.commitOK none) (invalid : Scanned q.indexOK (some i)) :
    Located base (.leave .badIndex) u ∧ reference b.scratch.bytes q = (17,none) :=
  ⟨h.site,(Rejection.index points i invalid).result h.work.ready⟩

theorem Launch.indices_observation (a : Launch s v u .indices base)
    (d : Launch t w z .indices base) (level : s.regs.get .rsp = t.regs.get .rsp)
    (one : v.regs.get .rsi = v.regs.get .rsp + 8#64)
    (two : w.regs.get .rsi = w.regs.get .rsp + 8#64)
    (b : Buffers) (q : Request) :
    IndexEntry.publicTrace b q (CallSite.indices.target base) u =
    IndexEntry.publicTrace b q (CallSite.indices.target base) z := by
  rw [IndexEntry.publicTrace,IndexEntry.publicTrace,a.second,d.second,one,two,
    ← a.sp,← d.sp,a.frame.level,d.frame.level,level]

#print axioms Working.indices_args
#print axioms IndexMark.Finished.bad
#print axioms Launch.indices_observation
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
