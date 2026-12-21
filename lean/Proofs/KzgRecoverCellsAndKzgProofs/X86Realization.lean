import Proofs.KzgRecoverCellsAndKzgProofs.X86Invocation

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
open Crypto.Baseline (Address)
open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (rangeEvents)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.X86_64 (Event Environment)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
variable {ctx : Context} {child : Extension ctx} {s t u w z : Cpu} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}
open Crypto.BlsClearCofactor.X86_64 (Permits)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment)
    (r : Complete (c.driver env) c.info.rom c.info.fk c.info.layout c.info.arg xs t) :
    c.Run env xs t ∧ c.Result t ∧ Safe c.info.program xs := by
  exact ⟨r.path,⟨Post.make r.post,r.fixed⟩,r.safe⟩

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
      obtain ⟨xs,u,z,n,h,k⟩ := p.plan.paired q.plan same.2.1
        (Call.driver ⟨i,s,p⟩ left) (Call.driver ⟨i,t,q⟩ right)
      obtain ⟨run,res,access⟩ := Call.realize ⟨i,s,p⟩ left h
      obtain ⟨path,result,held⟩ := Call.realize ⟨i,t,q⟩ right k
      exact ⟨_,_,xs,n,run,path,res,result,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
