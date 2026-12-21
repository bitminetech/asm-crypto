import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCosetRun
import Proofs.KzgVerifyCellKzgProofBatch.RISCVInterpolationChain

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 7500000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
open Crypto.RISCV64 (CPU Addr Access MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.Kzg.CosetFft.RISCV64
open Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Rebase (Chain)
open Crypto.Kzg.Interpolate.RISCV64 (opPermissions fftPermissions)
open Crypto.Kzg.ComputeCells.RISCV64 (Holds)
open private Crypto.Kzg.ComputeCells.RISCV64.wrap Crypto.Kzg.ComputeCells.RISCV64.liftPoly from Proofs.KzgComputeCells.RISCVFrame
open Crypto.Kzg.ComputeCells.RISCV64 (wrap liftPoly)
variable {base : Addr} {s t u : CPU} {a : Call base} {env : Environment base a.cpu}
  {i : Nat} {m n : Machine} {es : Trace} {p : Addr} {sh : Bool}

theorem component (run : Native env i m s sh es n t) :
    Chain env.schedule i m s es n t := by
  unfold Native at run
  split at run
  · exact .poly run
  · exact .fft _ run.1

theorem chain (h : Verified a env es t) :
    ∃ last, Chain env.schedule 0 env.machine a.cpu es last t ∧ StateAgrees last t ∧
      SystemRegistersAgree env.machine last ∧ 0 < es.length := by
  obtain ⟨u,x,v,y,mu,mx,mv,my,last,l,r,rfl,first,one,mid,two,final,state,sys⟩ := h.execution
  refine ⟨last,?_,state,sys,?_⟩
  · refine .append (n := my) (y := y) (.append (n := mv) (y := v)
      (.append (n := mx) (y := x) (.append (.wrapper first) ?_) ?_) ?_) ?_
    · simpa only [Nat.zero_add] using component one
    · simpa only [Nat.zero_add,List.length_append,middleTick] using Chain.wrapper mid
    · simpa only [Nat.zero_add,List.length_append,middleTick,secondTick] using component two
    · simpa only [Nat.zero_add,List.length_append,middleTick,secondTick] using Chain.wrapper final
  · have pos : 0 < (prologue a.cpu).length := Nat.zero_lt_succ _
    simp only [joined,List.length_append,initialTrace]
    omega

theorem kept (run : Native env i m s sh es n t) (h : Holds env.schedule p) :
    t.mem.perm p = s.mem.perm p := by
  unfold Native at run
  split at run
  · exact opPermissions run liftPoly h
  · exact fftPermissions run.1 h

theorem permissions (h : Verified a env es t) : (returned base a.cpu t).mem.perm = a.cpu.mem.perm := by
  funext q
  by_cases hq : (scope base a.cpu).exclusive q
  · have stay : Holds env.schedule q := fun j x => (env.schedule.preserves j x q (.inr hq)).symm
    rw [Arm64.Memory.perm,owned hq]
    obtain ⟨_,_,_,_,_,_,_,_,_,l,r,_,first,one,mid,two,last,_⟩ := h.execution
    exact (opPermissions last wrap stay).trans ((kept two stay).trans
      ((opPermissions mid wrap stay).trans ((kept one stay).trans (opPermissions first wrap stay))))
  · rw [Arm64.Memory.perm,outside hq]
    rfl

#print axioms component
#print axioms chain
#print axioms kept
#print axioms permissions
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Entrance.Cosets
