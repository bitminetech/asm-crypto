import Proofs.KzgRecoverCellsAndKzgProofs.X86ValidationFlow
import Proofs.KzgVerifyCellKzgProofBatch.X86ExpansionFlow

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

open Crypto.Baseline (Authority)
open Crypto.BlsXmd.X86_64 (stable_of_platform)
open private Invocation.codeAt from Proofs.KzgBitReversal.X86Equal
inductive Expanding (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | roots (p : Transform.Phase) {i x e y} (auth : Authority)
      (run : Crypto.Kzg.RootsOfUnity.Qualified.X86_64.LinkedSchedule
        (Transform.target ctx.place p.step) auth env i x e y) : Expanding ctx env i x e y
  | reverse {i x e y} (run : Crypto.KzgBitReversal.X86_64.ScheduledExecution
      Crypto.KzgBitReversal.x86Instructions (Transform.target ctx.place .reverse)
      ctx.place.auth env i x e y) : Expanding ctx env i x e y

theorem roots {p : Transform.Phase} {first : Transform.First p ctx.place s}
    (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (roots : Transform.Natural first xs log t) : Serial ctx child s (xs ++ log) t := by
  have one := wrap (child := child) g roots.path
  have two : Flow ctx child (Transform.launch ctx.place p.step s) log t := by
    have path := roots.body.path
    have full : ScopedAuthority ctx.parent first.call.authority := first.auth.symm ▸ g.perm
    have small : ScopedAuthority ctx.parent first.call.borrowed.authority :=
      ⟨fun p h => full.read p h.1, fun p h => full.write p h.1, fun p h => full.exec p h.1⟩
    refine ⟨path.keeps_platform,⟨g.perm⟩,path.borrowed_accesses small,?_⟩
    intro env tick m same
    obtain ⟨n,way,agree⟩ := path.scheduled env small
      (fun r j hj => full.exec _ (first.call.codeExec r j hj).2)
      (fun j hj => full.exec _ (first.call.multiplyExec j hj).2) tick m same
    exact ⟨n,.call (accept env (.roots p _ way)),agree⟩
  exact join one two

theorem reverse {second : Transform.Second ctx.place s}
    (accept : Contains child (Expanding ctx)) (g : Rights ctx s)
    (reverse : Transform.Reversal second xs log t) : Serial ctx child s (xs ++ log) t := by
  have three := wrap (child := child) g reverse.path
  have path := reverse.body.path
  unfold Transform.ReversePath at path
  rw [second.machine,second.auth] at path
  have allowed := path.borrowed_accesses g.perm
  refine join three ⟨stable_of_platform path.keeps_platform,⟨g.perm⟩,allowed,?_⟩
  intro env tick m same
  have text := second.call.codeAccess
  rw [second.auth] at text
  obtain ⟨n,way,agree⟩ := path.scheduled env allowed
    (fun j hj => g.perm.exec _ (text _ (Invocation.codeAt second.call j
      (by simpa only [Crypto.KzgBitReversal.X86_64.image_length] using hj))).2) tick m same
  exact ⟨n,.call (accept env (.reverse way)),agree⟩

#print axioms roots
#print axioms reverse
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
