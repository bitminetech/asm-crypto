import Proofs.KzgRecoverCellsAndKzgProofs.X86FieldFlow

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

def Index (ctx : Context) : Extension ctx := fun env =>
  Crypto.X86_64.Linked.LinkedSchedule (RootIndex.family ctx.place.adx ctx.place.base) ctx.place.auth env

structure Active (ctx : Context) (child : Extension ctx) (v : Input) (u : Cpu) : Prop
    extends Start ctx child v u where
  index : Contains child (Index ctx)
  mul : Contains child (Multiplying ctx)
  field : Contains child (Field ctx)

theorem descending (a : Active ctx child v u) (g : Rights ctx s)
    (h : Descending.Trail ctx.place l v u s xs t) : Serial ctx child s xs t := by
  induction h with
  | start => exact Flow.nil g
  | test _ _ _ _ path ih | back _ _ _ _ path ih => exact join ih (wrap ih.next path)
  | multiply _ r _ ih => exact join ih (factorMul a.mul ih.next r)
  | subtract _ r _ ih => exact join ih (sub a.field ih.next r)
  | negate _ r _ ih => exact join ih (neg a.field ih.next r)

theorem scan {hist res} (a : Active ctx child v u)
    (h : Scan.Run ctx.place l v u hist res xs s) : Serial ctx child u (hist.events ++ xs) s := by
  cases h with
  | exit path => rw [List.append_nil]; exact scattered a.toStart path
  | list before path _ =>
    have f := scattered a.toStart before
    exact join f (wrap f.next path)

theorem outer {phase i} (a : Active ctx child v u) (g : Rights ctx s)
    (h : Factors.Trail ctx.place l v u s ys phase i xs t) : Serial ctx child s xs t := by
  induction h with
  | start => exact Flow.nil g
  | test _ p ih | select _ p ih | lead _ p ih | count _ p ih | advance _ p ih =>
    exact join ih (wrap ih.next p)
  | lookup _ r ih =>
    have f := wrap (child := child) ih.next r.path
    exact join ih (join f (.linked f.next r.reverse.path g.perm
      (fun _ j hj => g.perm.exec _ (ctx.place.text.code j hj).2)
      (fun env {_ _ _} p => a.index env p)))
  | root _ p ih | shift _ p ih => exact join ih (wrap ih.next p.path)
  | descend _ d ih => exact join ih (descending a ih.next d.trail)

theorem factors {hist res} (a : Active ctx child v u)
    (h : Factors.Run ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Factors.Record.events,List.append_nil] using scan a path
  | product prior start result =>
    obtain ⟨b,d,e,t,p,q,r,rfl,rfl⟩ := start.replay
    have f := scan a prior
    have j := wrap (child := child) f.next p
    have k := join j (wrap j.next q.path)
    have m := join f (join k (wrap k.next r))
    exact join m (outer a m.next result.trail)

theorem placed {hist res} (a : Active ctx child v u)
    (h : Stride.Run ctx.place l v u hist res s) : Serial ctx child u hist.events s := by
  cases h with
  | exit path => simpa only [Stride.Record.events,List.append_nil] using factors a path
  | placed prior wipe stride _ =>
    have f := factors a prior
    have p := join f (clearing a.transfer f.next wipe)
    exact join p (wrap p.next stride)

#print axioms descending
#print axioms scan
#print axioms outer
#print axioms factors
#print axioms placed
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
