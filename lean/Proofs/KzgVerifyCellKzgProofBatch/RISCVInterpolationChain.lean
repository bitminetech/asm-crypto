import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationRebase
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationPermissions

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
open Crypto.RISCV64 (CPU Addr Access MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.Interpolate.RISCV64 (SailWrapper BitSail)
variable {P Q : Addr → Prop} {env : MemorySchedule P} {actual : MemorySchedule Q}
  {tick i : Nat} {m n f k : Machine} {s t u x y : CPU} {es : List (List Access)}

open Crypto.Kzg.Interpolate.RISCV64
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (memoryEvent)
variable {base : Addr} {c : FullCall base} {e : FullEnvironment base c.cpu}

theorem initialChain (h : SailExecution c.toCall e.toEnvironment es n t) :
    Chain e.schedule 0 e.machine c.cpu es n t := by
  obtain ⟨before,roots,prep,reverse,setup,inner,start,mid,entry,swapped,u,
    ms,mr,mc,mb,mf,rfl,head,root,second,⟨_,_,_,bit⟩,third,fft,_⟩ := h
  refine .append (n := mf) (y := u) (.append (n := mb) (y := swapped) (.append (n := mc) (y := entry)
    (.append (n := mr) (y := mid) (.append (.wrapper head) ?_) ?_) ?_) ?_) ?_
  · simpa only [Nat.zero_add] using (Chain.roots (env := e.schedule) (rescope root rfl))
  · simpa only [Nat.zero_add,List.length_append] using Chain.wrapper second
  · simpa only [Nat.zero_add,List.length_append] using (Chain.poly (env := e.schedule) (rescope bit rfl))
  · simpa only [Nat.zero_add,List.length_append] using Chain.wrapper third
  · simpa only [Nat.zero_add,List.length_append] using Chain.fft _ fft

theorem chain (h : Native c e es t) :
    ∃ last, Chain e.schedule 0 e.machine c.cpu es last t ∧ StateAgrees last t ∧
      SystemRegistersAgree e.machine last ∧ 0 < es.length ∧
      ∀ row ∈ es, ∀ op ∈ row, CallAccess (fullScope base c.cpu) (memoryEvent op) := by
  obtain ⟨pre,inv,scale,rfl,⟨r⟩⟩ := h
  refine ⟨r.final,?_,r.last.alive,r.stable.trans (r.first.system.trans
    (r.inverse.system.trans (r.second.system.trans (r.shift.system.trans r.last.system)))),?_,r.safe.2⟩
  · have first := initialChain (c := c) (e := e) r.sail
    have five : (invertTrace base).length = 5 := rfl
    have seven : (shiftTrace base).length = 7 := rfl
    refine .append (n := r.l) (y := r.z) (.append (n := r.k) (y := r.w) (.append (n := r.j) (y := r.v)
      (.append (n := r.i) (y := r.u) (.append first ?_) ?_) ?_) ?_) ?_
    · simpa only [Nat.zero_add] using Chain.wrapper r.first.ran
    · simpa only [List.length_append,Nat.zero_add,five] using
        (Chain.power (env := e.schedule) (rescope r.inverse.path rfl))
    · simpa only [List.length_append,Nat.zero_add,five] using Chain.wrapper r.second.ran
    · simpa only [List.length_append,Nat.zero_add,five,seven] using Chain.poly r.shift.path
    · simpa only [List.length_append,Nat.zero_add,five,seven] using Chain.wrapper r.last.ran
  · simp only [traceOf,List.length_append,show (invertTrace base).length = 5 from rfl]
    omega

#print axioms initialChain
#print axioms chain
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase
