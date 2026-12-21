import Proofs.KzgRecoverCellsAndKzgProofs.RISCVCallee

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

open Crypto.Kzg.Fk20.RISCV64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : CPU}

attribute [local irreducible] launch
open Crypto.BlsXmd.RISCV64 (Plain)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Allowed)
open Crypto.BlsClearCofactor.RISCV64 (Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeRights)

structure Driver (ctx : Context) (u : CPU) where
  env : Ambient ctx.parent
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine u

def Stable (s t : CPU) : Prop := Plain s t

def Safe (ctx : Context) (e : Transform.Log) : Prop :=
  Allowed ctx.parent (nativeEvents e)

variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log} {m n k : Machine}

theorem Safe.append (h : Safe ctx xs) (g : Safe ctx log) : Safe ctx (xs ++ log) := by
  unfold Safe at *
  simp only [nativeEvents,List.map_append]
  exact fun a hit => (List.mem_append.mp hit).elim (h a) (g a)

theorem Agree.stable (h : Agree ctx s t) : Stable s t := by
  constructor <;> simp only [CPU.reg,h.regs]

theorem Stable.chain (h : Stable s t) (g : Stable t z) : Stable s z :=
  Plain.trans h g

structure Front (d : Driver ctx u) (xs : Transform.Log) (s x : CPU) (n : Machine) : Prop where
  path : Scheduled ctx (Callee ctx) d.env 0 d.machine u (nativeEvents xs) n x
  safe : Safe ctx xs
  fixed : Stable u x
  same : Agree ctx s x
  board : ScalarBoard n
  state : StateAgrees n x
  system : SystemRegistersAgree d.machine n

theorem front (p : Visit ctx (Callee ctx) d.env 0 d.machine u u (nativeEvents xs) n s x) :
    Front d xs s x n := by
  have same : Agree ctx s x := ⟨p.live.agree.registers,p.live.agree.pc,p.live.agree.memory⟩
  exact ⟨p.path,p.access,Stable.chain p.fixed same.stable,same,p.live.board,p.live.state,p.system⟩

#print axioms Safe.append
#print axioms Agree.stable
#print axioms Stable.chain
#print axioms front
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
