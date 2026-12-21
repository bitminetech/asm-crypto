import Proofs.KzgRecoverCellsAndKzgProofs.X86ShortFlow
import Proofs.KzgFrPow.X86Platform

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

open Crypto.Baseline (CallAccess KeepsBorrowed)
open Crypto.X86_64 (ReadsAgree ReportedAccess)
open Crypto.X86_64.FieldReplay (fetch fetch_agrees)
open Crypto.HMACSHA256.X86_64 (authorized_event PermittedAccesses)
open Crypto.Kzg.FrPow.X86_64 (LinkedForm)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.BatchImages.X86_64 (decodeChunk)

inductive Simd (ctx : Context) (env : Environment ctx.parent) : Nat → Cpu → Log → Cpu → Prop where
  | step {tick : Nat} {s : Cpu} {i : Instr} {data : List Crypto.ARM64.Imported.DataAccess}
      (live : s.ms = none)
      (fetched : fetch decodeChunk (Calls.bytes ctx.place.adx .recover) ctx.place.base
        {s with mem := env.memory tick s} = some i)
      (form : LinkedForm s i data) (grants : PermittedAccesses ctx.place.auth s i data) :
      Simd ctx env tick s [(s.rip,i,data)] (X86.step i {s with mem := env.memory tick s})

theorem simd (accept : Contains child (Simd ctx)) (g : Rights ctx s)
    (h : ProductCopy.Walk ctx.place s xs t) : Serial ctx child s xs t := by
  induction h with
  | nil => exact .nil g
  | @step s t i log data live fetched form grants _ ih =>
    have owned : CallAccess ctx.parent (ReportedAccess s.rip i data) :=
      authorized_event (event := (s.rip, i, data)) g.perm (fun p h => (grants.1 p h).2)
        (fun a location p h => (grants.2 a location p h).2)
    have first : Flow ctx child s [(s.rip,i,data)] (X86.step i s) := by
      refine ⟨form.platform live,⟨g.perm⟩,?_,?_⟩
      · intro e he
        obtain rfl := List.mem_singleton.mp he
        exact owned
      intro env tick m same
      let current : Cpu := {s with mem := m}
      let incoming := env.memory tick current
      have before : KeepsBorrowed ctx.parent s.mem.read incoming.read := same.trans (env.keeps tick current)
      have read : ReadsAgree data s.mem incoming := fun p h => before p (owned.1 p (.inr h))
      obtain ⟨next,stepState,after⟩ := form.locality incoming live read before
      have atSite := (fetch_agrees (decoder := decodeChunk) (s := s) (m := incoming) before
        (fun j hj => g.perm.exec _ (ctx.place.text.code j hj).2)).trans fetched
      refine ⟨next,.call (accept env ?_),after⟩
      rw [← stepState]
      exact .step live atSite (form.overlay m) grants
    exact first.append (ih first.next)

#print axioms simd
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
