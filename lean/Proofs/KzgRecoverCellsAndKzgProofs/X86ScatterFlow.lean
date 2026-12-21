import Proofs.KzgRecoverCellsAndKzgProofs.X86ExpansionFlow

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

open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64

inductive Transfer (ctx : Context) (env : Environment ctx.parent) :
    Nat → Cpu → Log → Cpu → Prop where
  | clear {i x e y} (run : LinkedSchedule
      (VerifyCellKzgProofBatch.X86_64.Entrance.Clear.family (Calls.bytes ctx.place.adx .recover) ctx.place.base)
      ctx.place.auth env i x e y) : Transfer ctx env i x e y
  | move {i x e y} (run : LinkedSchedule
      (PointArgs.family (Calls.bytes ctx.place.adx .recover) ctx.place.base)
      ctx.place.auth env i x e y) : Transfer ctx env i x e y

theorem move (accept : Contains child (Transfer ctx)) (g : Rights ctx s)
    (h : Move.Path ctx.place s xs t) : Flow ctx child s xs t :=
  .linked g h g.perm (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2)
    (fun env {_ _ _} run => accept env (.move run))

structure Start (ctx : Context) (child : Extension ctx) (v : Input) (u : Cpu) : Prop where
  rights : Rights ctx u
  decoder : Contains child (Decoder ctx)
  root : Contains child (Expanding ctx)
  pc : u.rip = ctx.place.base
  text : Text ctx
  transfer : Contains child (Transfer ctx)

theorem clearing {site q} (accept : Contains child (Transfer ctx)) (g : Rights ctx s)
    (h : Clear.Run site ctx.place q s xs log t) : Serial ctx child s (xs ++ log) t := by
  have a := wrap (child := child) g h.launch
  exact join a (.linked a.next h.path g.perm
    (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2)
    (fun env {_ _ _} run => accept env (.clear run)))

theorem copying (accept : Contains child (Transfer ctx)) (g : Rights ctx s)
    (h : Scatter.History ctx.place s xs t) : Serial ctx child s xs t := by
  induction h with
  | last p => exact wrap g p
  | more p q _ ih =>
    have a := wrap (child := child) g p
    have b := join a (move accept a.next q)
    exact join b (ih b.next)

theorem route {tr : Scatter.Trace} (a : Start ctx child v u) (g : Rights ctx s)
    (h : Scatter.Route ctx.place l v u ys s tr t) : Serial ctx child s tr.events t := by
  have first := clearing a.transfer (child := child) g h.clear
  have second := join first (copying a.transfer first.next h.copy)
  have third := join second (reverse a.root second.next h.perm)
  simpa only [Scatter.Trace.events,List.append_assoc] using
    join third (roots a.root third.next h.roots)

theorem scattered {hist res} (a : Start ctx child v u) (h : Scatter.Run ctx.place l v u hist res s) :
    Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Scatter.Record.events,Option.map,Option.getD,List.append_nil] using
      validation a.decoder a.rights a.text a.pc path
  | next path r =>
    have first := validation a.decoder a.rights a.text a.pc path.checked
    have second := join first (roots a.root first.next path.execution)
    simpa only [Scatter.Record.events,Option.map,Option.getD,List.append_assoc] using
      join second (route a second.next r)

#print axioms move
#print axioms clearing
#print axioms copying
#print axioms route
#print axioms scattered
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
