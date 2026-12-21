import Proofs.KzgRecoverCellsAndKzgProofs.ARMInvocation

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
open Crypto.Baseline (Address)
open Arm64 Crypto.ARM64.Imported
open Crypto.HMACSHA256.ARM64 (decodedEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.ARM64.Imported
local notation "Machine" => Crypto.ARM64.CallFrame.State
variable {ctx : Context} {child : Extension ctx} {s t u w z : State} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}
open Crypto.Baseline (CallAccess)
variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment)
    (r : Complete (c.driver env) c.info.rom c.info.fk c.info.layout c.info.arg xs t) :
    c.Run env xs ⟨t,c.fpcr⟩ ∧ c.Result ⟨t,c.fpcr⟩ ∧ Safe c.info.program xs := by
  have f : Crypto.Kzg.VerifyImpl.ARM64.Stages.Fixed true c.cpu t := r.fixed
  exact ⟨⟨rfl,r.path⟩,⟨Post.make r.post,rfl,f.platform,f.vectors,f.fpsr,f.threadPointer⟩,r.safe⟩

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
      obtain ⟨xs,u,z,n,h,k⟩ := p.plan.paired q.plan same.2.1 same.2.2
        (Call.driver ⟨i,s,fp,p⟩ left) (Call.driver ⟨i,t,fq,q⟩ right)
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,s,fp,p⟩ left h
      obtain ⟨path,result,held⟩ := Call.realize ⟨i,t,fq,q⟩ right k
      exact ⟨_,_,xs,n,run,path,res,result,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
