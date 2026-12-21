import Proofs.KzgRecoverCellsAndKzgProofs.RISCVFieldFlow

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

structure Active (ctx : Context) (child : Extension ctx) (v : Input) (u : CPU) : Prop
    extends Start ctx child v u where
  mul : Contains child (Multiplying ctx)

theorem descending (a : Active ctx child v u) (g : Rights ctx s)
    (h : Descending.Trail ctx.place l v u s xs t) : Serial ctx child s xs t := by
  induction h with
  | start => exact Flow.nil g
  | test _ _ _ _ path ih | back _ _ _ _ path ih => exact join ih (wrap ih.next path)
  | multiply _ r _ ih => exact join ih (factorMul a.mul ih.next r)
  | subtract _ r _ ih => exact join ih (sub a.decoder ih.next r)
  | negate _ r _ ih => exact join ih (neg a.decoder ih.next r)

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
    exact join ih (join f (wrap f.next r.reverse.path))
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
    have p := join f (clearing f.next wipe)
    exact join p (wrap p.next stride)

#print axioms descending
#print axioms scan
#print axioms outer
#print axioms factors
#print axioms placed
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
