import Proofs.KzgRecoverCellsAndKzgProofs.X86SimdFlow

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

structure Working (ctx : Context) (child : Extension ctx) (v : Input) (u : Cpu) : Prop
    extends Active ctx child v u where
  vector : Contains child (Simd ctx)

theorem duplicate {b} (a : Working ctx child v u) (g : Rights ctx s)
    (h : Duplicate.Run b ctx.place l v s xs log t) : Serial ctx child s (xs ++ log) t := by
  have p := wrap (child := child) g h.path
  exact join p (move a.transfer p.next h.result.path)

theorem forward {hist res} (a : Working ctx child v u)
    (h : Duplicate.Reach ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Duplicate.History.events,List.append_nil] using placed a.toActive path
  | forward prior run _ =>
    have f := placed a.toActive prior
    exact join f (duplicate a f.next run)

theorem iteration {p i e} (a : Working ctx child v u) (g : Rights ctx s)
    (h : PointLoop.Round p ctx.place l v i s e t) : Serial ctx child s e.events t := by
  cases h with
  | run call prepare copy back =>
    have f := pointMul a.mul g call
    have j := join f (wrap f.next prepare)
    have k := join j (simd a.vector j.next copy.path)
    exact join k (wrap k.next back)

theorem rounds {p i e} (a : Working ctx child v u) (g : Rights ctx s)
    (h : PointLoop.Trail p ctx.place l v s i e t) : Serial ctx child s (PointLoop.logs e) t := by
  induction h with
  | start => exact Flow.nil g
  | step _ now ih =>
    simpa only [PointLoop.logs,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.append_nil]
      using join ih (iteration a ih.next now)

theorem pointwise {p e} (a : Working ctx child v u) (g : Rights ctx s)
    (h : PointLoop.Run p ctx.place l v s xs e t) : Serial ctx child s (xs ++ PointLoop.logs e) t := by
  have f := wrap (child := child) g h.first
  exact join f (rounds a f.next h.rounds)

#print axioms duplicate
#print axioms forward
#print axioms iteration
#print axioms rounds
#print axioms pointwise
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
