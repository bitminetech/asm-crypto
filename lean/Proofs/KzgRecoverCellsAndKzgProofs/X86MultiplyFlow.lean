import Proofs.KzgRecoverCellsAndKzgProofs.X86ScatterFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86PowerFlow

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

open Crypto.Kzg.FrMul.X86_64 (Invocation ScheduledExecution)
open Crypto.BlsXmd.X86_64 (stable_of_platform)

inductive Multiplying (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | mul {i x e y}
      (run : ScheduledExecution (FactorCall.target ctx.place .mul) ctx.place.auth env i x e y) :
      Multiplying ctx env i x e y

theorem multiply {e : Log} {c : Invocation (FactorCall.target ctx.place .mul)}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx c.cpu)
    (same : c.authority = ctx.place.auth) (run : Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.Run c e) :
    Flow ctx child c.cpu e (Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Multiply.out c.cpu) := by
  have path := run.path
  have text := c.codeRights
  rw [same] at path text
  refine ⟨stable_of_platform path.platform,
    ⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m eq
  obtain ⟨n,way,held⟩ := path.scheduled env g.perm
    (fun j hj => g.perm.exec _ (text.code j hj).2) tick m eq
  exact ⟨n,.call (accept env (.mul way)),held⟩

theorem factorMul {zero} {j : FactorCall.Product.Site zero ctx.place s}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s) (run : FactorCall.Product.Ran j xs log t) :
    Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g run.path
  rw [← j.machine] at before
  rw [run.output]
  cases zero <;> exact join before (multiply accept before.next j.auth run.body)

theorem pointMul {p} {j : Products.Site p ctx.place s}
    (accept : Contains child (Multiplying ctx)) (g : Rights ctx s) (run : Products.Ran j xs log t) :
    Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g run.path
  rw [← j.machine] at before
  rw [run.output]
  cases p <;> exact join before (multiply accept before.next j.auth run.body)

#print axioms multiply
#print axioms factorMul
#print axioms pointMul
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
