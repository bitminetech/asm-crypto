import Proofs.KzgRecoverCellsAndKzgProofs.X86MultiplyFlow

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
open Crypto.BlsXmd.X86_64 (stable_of_platform)

inductive Field (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | sub {i x e y} (run : Crypto.Kzg.FrSub.X86_64.ScheduledExecution Crypto.Kzg.FrSub.x86Instructions
      (FactorCall.target ctx.place .sub) ctx.place.auth env i x e y) : Field ctx env i x e y
  | neg {i x e y} (run : Crypto.KzgFrNeg.X86_64.ScheduledExecution Crypto.KzgFrNeg.x86Instructions
      (FactorCall.target ctx.place .neg) ctx.place.auth env i x e y) : Field ctx env i x e y

theorem sub {j : FactorCall.Minus.Site ctx.place s}
    (accept : Contains child (Field ctx))
    (g : Rights ctx s) (h : FactorCall.Minus.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := h.body.path
  have text := j.call.codeAccess
  rw [j.auth] at path text
  refine join before ⟨stable_of_platform path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m same
  have size : Crypto.Keccak256.byteLength Crypto.Kzg.FrSub.x86Instructions = 100 := by decide +kernel
  obtain ⟨n,way,held⟩ := path.scheduled env g.perm
    (fun i hi => g.perm.exec _ (text _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      j.call.codeExtent i (by rw [size] at hi;exact hi))).2) tick m same
  exact ⟨n,.call (accept env (.sub way)),held⟩

theorem neg {j : FactorCall.Constant.Site ctx.place s}
    (accept : Contains child (Field ctx))
    (g : Rights ctx s) (h : FactorCall.Constant.Ran j xs log t) : Serial ctx child s (xs ++ log) t := by
  have before := wrap (child := child) g h.path
  rw [← j.machine] at before
  rw [h.output]
  have path := h.body.path
  have text := j.call.codeAccess
  rw [j.auth] at path text
  refine join before ⟨stable_of_platform path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses g.perm,?_⟩
  intro env tick m same
  have size : Crypto.Keccak256.byteLength Crypto.KzgFrNeg.x86Instructions = 94 := by decide +kernel
  obtain ⟨n,way,held⟩ := path.scheduled env (path.borrowed_accesses g.perm)
    (fun i hi => g.perm.exec _ (text _ (Crypto.ARM64.Imported.caller_region_contains_offset _
      j.call.codeExtent i (by rw [size] at hi;exact hi))).2) tick m same
  exact ⟨n,.call (accept env (.neg way)),held⟩

#print axioms sub
#print axioms neg
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
