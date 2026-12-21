import Proofs.KzgRecoverCellsAndKzgProofs.ARMDecoderFlow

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

abbrev Serial (ctx : Context) (child : Extension ctx) (s : State) (xs : Transform.Log) (t : State) :=
  Flow ctx child s xs t

theorem join (f : Serial ctx child s xs t) (g : Serial ctx child t log z) :
    Serial ctx child s (xs ++ log) z := by
  exact f.append g

theorem wrap (g : Rights ctx s) (path : Blocks.Path ctx.place s xs t) :
    Serial ctx child s xs t := Flow.wrapper g path

theorem rows {j res} (accept : Contains child (Decoder ctx)) (g : Rights ctx s)
    (h : Rows.Segment ctx.place l v u s xs j res t) :
    Serial ctx child s (xs ++ Rows.flatten j) t := by
  have a := wrap (child := child) g h.init
  exact join a (cells accept a.next h.run)

theorem validation {hist res} (accept : Contains child (Decoder ctx)) (g : Rights ctx u)
    (pc : u.pc = ctx.place.base) (h : Rows.Validation ctx.place l v u hist res s) :
    Serial ctx child u hist.events s := by
  cases h with
  | early path _ => exact screen accept g pc path
  | invalid path seg exit _ =>
    have one := screen accept g pc path
    have two := join one (rows accept one.next seg)
    rw [Rows.History.events,List.append_assoc _ _ (Rows.flatten _)]
    exact join two (wrap two.next exit)
  | passed path seg _ =>
    have one := screen accept g pc path
    rw [Rows.History.events,List.append_nil,List.append_assoc]
    exact join one (rows accept one.next seg)

#print axioms join
#print axioms wrap
#print axioms rows
#print axioms validation
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
