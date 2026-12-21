import Proofs.KzgVerifyCellKzgProofBatch.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 9500000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
open Crypto.Baseline (Address BorrowScope Region KeepsBorrowed)
open X86
open Crypto.X86_64 (byteView)
open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.BlsMillerLoop (Unchanged)
open Entrance (stack)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {base : Address} {s t : Cpu}

theorem Call.realize (c : Call base) (env : c.Environment) {log : Log}
    (h : Validation.Journey c.info.image c.info.rom c.info.program.parent c.info.program.place
      c.info.layout c.info.arg c.cpu log t)
    (post : Validation.Result c.info.layout c.info.arg c.cpu t) :
    ∃ out, c.Run env log out ∧ c.Result out ∧ Permits c.info.program.parent log := by
  have flow := journey c.entry.images c.entry.rights c.entry.plan.resources.screen.loaded.pc h
  obtain ⟨m,walk,cells⟩ := flow.run env 0 c.cpu.mem (.refl _ _)
  exact ⟨_,walk,⟨c.entry.publish post m cells,flow.fixed⟩,flow.access⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ Permits c.info.program.parent log ∧ Permits d.info.program.parent log := by
  cases c with
  | mk i s p =>
    cases d with
    | mk j t q =>
      have eq : i = j := same.1
      subst j
      obtain ⟨xs,u,z,bound,h,k,a,b⟩ := p.plan.executions q.plan same.2.1
      obtain ⟨o,run,res,access⟩ := Call.realize ⟨i,s,p⟩ left h a
      obtain ⟨y,path,ok,held⟩ := Call.realize ⟨i,t,q⟩ right k b
      exact ⟨o,y,xs,bound,run,path,res,ok,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.X86_64.Native
