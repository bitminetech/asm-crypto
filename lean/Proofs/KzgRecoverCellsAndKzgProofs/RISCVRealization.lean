import Proofs.KzgRecoverCellsAndKzgProofs.RISCVInvocation

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6000000
namespace Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
open Crypto.Baseline (Address)
open Crypto.RISCV64 (CPU)
open Crypto.Poly1305.RISCV64 (execute observations)

open Entrance
open EthLib.Cryptography.Kzg (CosetEvals)
open Crypto.Baseline (Address Region)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log)
open Crypto.RISCV64.SailPort
open Crypto.BlsClearCofactor.RISCV64 (Ambient)
variable {ctx : Context} {child : Extension ctx} {s t u w z : CPU} {l : Layout} {v : Input}
  {ys : List CosetEvals} {xs log tr es fs : Transform.Log}
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
variable {base : Address}

theorem Call.realize (c : Call base) (env : c.Environment)
    (r : Complete (c.driver env) c.info.rom c.info.fk c.info.layout c.info.arg xs t) :
    c.Run env (nativeEvents xs) t ∧ c.Result t ∧ Safe c.info.program xs := by
  have f : Crypto.BlsXmd.RISCV64.Plain c.cpu t := r.fixed
  have post := Post.make r.post
  exact ⟨⟨xs,rfl,r.path⟩,⟨post,post.restored.ret.trans c.entry.link,f.gp,f.tp⟩,r.safe⟩

theorem Call.paired (c d : Call base) (left : c.Environment) (right : d.Environment)
    (same : c.Same d) :
    ∃ a b log, List.length log ≤ c.bound ∧ c.Run left log a ∧ d.Run right log b ∧
      c.Result a ∧ d.Result b ∧ Allowed c.info.program.parent log ∧ Allowed d.info.program.parent log := by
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
      exact ⟨_,_,(nativeEvents xs),by simpa only [nativeEvents,List.length_map] using n,run,path,res,result,access,held⟩

#print axioms Call.realize
#print axioms Call.paired
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
