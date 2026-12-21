import Proofs.KzgRecoverCellsAndKzgProofs.X86Callee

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

open Crypto.Kzg.Fk20.X86_64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.X86_64 (byteView)
open Crypto.Baseline (KeepsBorrowed)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : Cpu}

attribute [local irreducible] launch
open Crypto.X86_64.SHA (stablePlatform)
open Crypto.BlsClearCofactor.X86_64 (Permits)

structure Driver (ctx : Context) (_u : Cpu) where
  env : Environment ctx.parent

def Stable (s t : Cpu) : Prop := stablePlatform t = stablePlatform s

def Safe (ctx : Context) (e : Transform.Log) : Prop :=
  Permits ctx.parent e

variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log}

theorem Safe.append (h : Safe ctx xs) (g : Safe ctx log) : Safe ctx (xs ++ log) := by
  exact fun a hit => (List.mem_append.mp hit).elim (h a) (g a)

theorem Agree.stable (h : Agree ctx s t) : Stable s t := by
  rw [h.regs];rfl

theorem Stable.chain (h : Stable s t) (g : Stable t z) : Stable s z :=
  Eq.trans g h

structure Front (d : Driver ctx u) (xs : Transform.Log) (s x : Cpu) : Prop where
  path : Scheduled ctx (Callee ctx) d.env 0 u xs x
  safe : Safe ctx xs
  fixed : Stable u x
  same : Agree ctx s x

theorem front (d : Driver ctx u) (p : Flow ctx (Callee ctx) u xs s) :
    ∃ x, Front d xs s x := by
  obtain ⟨m,path,mem⟩ := p.run d.env 0 u.mem (fun _ _ => rfl)
  have same : Agree ctx s {s with mem := m} := ⟨rfl,mem⟩
  exact ⟨_,path,p.access,Stable.chain p.fixed same.stable,same⟩

#print axioms Safe.append
#print axioms Agree.stable
#print axioms Stable.chain
#print axioms front
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
