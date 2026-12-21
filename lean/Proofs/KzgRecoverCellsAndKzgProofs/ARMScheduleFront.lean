import Proofs.KzgRecoverCellsAndKzgProofs.ARMCallee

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

open Crypto.Kzg.Fk20.ARM64 (Session)
open Crypto.Kzg.ComputeCells (Delegated)
open Crypto.BlsMillerLoop (Unchanged Stack)
open Crypto.HMACSHA256 (stackRegion)
open Publish (launch)
variable {rom : Region → Prop} {job : Session} {next : Option Session}
  {a : Publish.Permit rom job ctx.place l v u s} {x y : State}

attribute [local irreducible] launch
open Crypto.Kzg.VerifyImpl.ARM64.Stages (Fixed)
open Crypto.Baseline (CallAccess)

structure Driver (ctx : Context) (_u : State) where
  env : BorrowEnvironment ctx.parent (fun _ => True)
  fp : BitVec 32

def Stable (s t : State) : Prop := Fixed true s t

def Safe (ctx : Context) (e : Transform.Log) : Prop :=
  ∀ a ∈ e, CallAccess ctx.parent (observedAccessEvent a)

variable {d : Driver ctx u} {e : Driver ctx w} {f : Transform.Log}

theorem Safe.append (h : Safe ctx xs) (g : Safe ctx log) : Safe ctx (xs ++ log) := by
  exact fun a hit => (List.mem_append.mp hit).elim (h a) (g a)

theorem Agree.stable (h : Agree ctx s t) : Stable s t := by
  have reg : t.readReg64 .x18 = s.readReg64 .x18 := by
    simpa only [projection_read64] using (congrArg (fun cpu => cpu.readReg64 .x18) h.regs).symm
  have vec : t.vregs = s.vregs := (congrArg State.vregs h.regs).symm
  exact ⟨reg,Crypto.BlsXmd.ARM64.vector_registers vec,fun _ => vec,
    (congrArg State.fpsr h.regs).symm,(congrArg State.tpidrEl0 h.regs).symm⟩

theorem Stable.chain (h : Stable s t) (g : Stable t z) : Stable s z :=
  Fixed.trans h g

structure Front (d : Driver ctx u) (xs : Transform.Log) (s x : State) : Prop where
  path : Scheduled ctx (Callee ctx) d.env 0 ⟨u,d.fp⟩ xs ⟨x,d.fp⟩
  safe : Safe ctx xs
  fixed : Stable u x
  same : Agree ctx s x

theorem front (d : Driver ctx u) (p : Flow ctx (Callee ctx) u xs s) :
    ∃ x, Front d xs s x := by
  obtain ⟨x,path,regs,mem⟩ := p.run d.env d.fp 0 u rfl (fun _ _ => rfl)
  have same : Agree ctx s x := ⟨regs,mem⟩
  exact ⟨_,path,p.access,Stable.chain p.fixed same.stable,same⟩

#print axioms Safe.append
#print axioms Agree.stable
#print axioms Stable.chain
#print axioms front
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
