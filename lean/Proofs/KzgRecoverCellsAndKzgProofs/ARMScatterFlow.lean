import Proofs.KzgRecoverCellsAndKzgProofs.ARMExpansionFlow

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

structure Start (ctx : Context) (child : Extension ctx) (v : Input) (u : State) : Prop where
  rights : Rights ctx u
  decoder : Contains child (Decoder ctx)
  root : Contains child (Expanding ctx)
  pc : u.pc = ctx.place.base

theorem clearing {site q} (g : Rights ctx s)
    (h : Clear.Run site ctx.place q s xs log t) : Serial ctx child s (xs ++ log) t := by
  have a := wrap (child := child) g h.launch
  exact join a (wrap a.next h.body.path)

theorem copying (g : Rights ctx s)
    (h : Scatter.History ctx.place s xs t) : Serial ctx child s xs t := by
  induction h with
  | last p => exact wrap g p
  | more p q _ ih =>
    have a := wrap (child := child) g p
    have b := join a (wrap a.next q)
    exact join b (ih b.next)

theorem route {tr : Scatter.Trace} (a : Start ctx child v u) (g : Rights ctx s)
    (h : Scatter.Route ctx.place l v u ys s tr t) : Serial ctx child s tr.events t := by
  have first := clearing (child := child) g h.clear
  have second := join first (copying first.next h.copy)
  have third := join second (reverse a.root second.next h.perm)
  simpa only [Scatter.Trace.events,List.append_assoc] using
    join third (roots a.root third.next h.roots)

theorem scattered {hist res} (a : Start ctx child v u) (h : Scatter.Run ctx.place l v u hist res s) :
    Serial ctx child u hist.events s := by
  cases h with
  | exit path =>
    simpa only [Scatter.Record.events,Option.map,Option.getD,List.append_nil] using
      validation a.decoder a.rights a.pc path
  | next path r =>
    have first := validation a.decoder a.rights a.pc path.checked
    have second := join first (roots a.root first.next path.execution)
    simpa only [Scatter.Record.events,Option.map,Option.getD,List.append_assoc] using
      join second (route a second.next r)

#print axioms clearing
#print axioms copying
#print axioms route
#print axioms scattered
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
