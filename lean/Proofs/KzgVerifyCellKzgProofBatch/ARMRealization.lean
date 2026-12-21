import Proofs.KzgVerifyCellKzgProofBatch.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 8000000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native

open Arm64 (State)
open Crypto.Baseline (BorrowScope Address Region CallAccess)
open Crypto.ARM64.Imported
open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Crypto.Kzg.CellChallenge.ARM64 (Image)
open Crypto.BlsMillerLoop (Unchanged)
open Entrance (stack)
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {base : Address} {s t u : State} {e : Log}

theorem Call.realize (c : Call base) (env : c.Environment)
    (r : Validation.Journey c.info.image c.info.rom c.info.program.parent c.info.program.place
      c.info.layout c.info.arg c.cpu e t)
    (ok : Validation.Result c.info.layout c.info.arg c.cpu t) :
    ∃ out, c.Run env e out ∧ c.Result out ∧
      ∀ event ∈ e, CallAccess c.info.program.parent (observedAccessEvent event) := by
  have flow := journey c.entry.rights c.entry.plan.resources.screen.loaded.pc r
  obtain ⟨out,walk,regs,cells⟩ := flow.run env c.fpcr 0 c.cpu rfl (fun _ _ => rfl)
  have fixed := flow.fixed
  have x18 : out.readReg64 .x18 = t.readReg64 .x18 := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 .x18) regs).symm
  have vec : out.vregs = t.vregs := (congrArg State.vregs regs).symm
  exact ⟨⟨out,c.fpcr⟩,walk,⟨c.entry.publish ok regs cells,rfl,x18.trans fixed.platform,
    (Crypto.BlsXmd.ARM64.vector_registers vec).trans fixed.vectors,
    (congrArg State.fpsr regs).symm.trans fixed.fpsr,
    (congrArg State.tpidrEl0 regs).symm.trans fixed.threadPointer⟩,flow.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧
      (∀ event ∈ log, CallAccess c.info.program.parent (observedAccessEvent event)) ∧
      (∀ event ∈ log, CallAccess d.info.program.parent (observedAccessEvent event)) := by
  cases c with
  | mk i s fp p =>
    cases d with
    | mk j t fq q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,u,z,n,h,k,ok,good⟩ := p.plan.executions q.plan same.2.1 same.2.2
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,s,fp,p⟩ left h ok
      obtain ⟨y,path,result,held⟩ := Call.realize ⟨i,t,fq,q⟩ right k good
      exact ⟨o,y,xs,n,run,path,res,result,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.ARM64.Native
