import Proofs.KzgRecoverCellsAndKzgProofs.RISCVWrapperPair
import Proofs.HMACSHA256.BorrowedNative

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

open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
variable {base : Address}

theorem Plan.screen (p : Plan ctx rom next l v u) : Blocks.Screen ctx.place l v u :=
  p.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.first.validation.check.screen

structure Post (l : Layout) (v : Input) (u t : CPU) : Prop where
  restored : Blocks.Restored u t
  status : t.reg 10 = (reference v).1
  capacity : t.reg 10 = 1 ↔ v.capacity < BatchResult.required 0
  outcome : Rows.Rejected l v u t ∨ Success.Result l v u t

theorem Post.make (h : Rows.Rejected l v u t ∨ Success.Result l v u t) : Post l v u t := by
  have same : t.reg 10 = (reference v).1 := by
    rcases h with bad | ok
    · exact (congrArg Prod.fst bad.ref).symm
    · exact ok.status.trans (congrArg Prod.fst ok.answer).symm
  exact ⟨h.elim (fun z => z.restore) (fun z => z.restore),same,by rw [same,short_iff],h⟩

/-- The public inputs fix the lengths, indices, cell bytes, setup and capacity.
The two executions may differ in the initial output, scratch payload, stack and ambient memory. -/
structure Public where
  program : Context
  layout : Layout
  arg : Input
  rom : Region → Prop
  fk : Option Session

structure Admission (base : Address) (i : Public) (s : CPU) where
  plan : Plan i.program i.rom i.fk i.layout i.arg s
  placement : i.program.place.base = base
  aligned : base.toNat % 2 = 0
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1
  fit : (⟨base,Crypto.Keccak256.byteLength (Calls.bytes .recover) + 2⟩ : Region).Valid

structure Call (base : Address) where
  info : Public
  cpu : CPU
  entry : Admission base info cpu

structure Call.Environment (c : Call base) extends Ambient c.info.program.parent where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def Call.driver (c : Call base) (env : c.Environment) : Driver c.info.program c.cpu :=
  ⟨env.toAmbient,env.machine,env.board,env.initial⟩

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ ops, log = nativeEvents ops ∧
    Executed (c.driver env) c.info.rom c.info.fk c.info.arg ops out

noncomputable def Call.bound (c : Call base) := Success.total c.info.arg

structure Call.Result (c : Call base) (out : CPU) : Prop where
  post : Post c.info.layout c.info.arg c.cpu out
  returned : out.pc = c.cpu.reg 1
  gp : out.reg 3 = c.cpu.reg 3
  tp : out.reg 4 = c.cpu.reg 4

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    Placed.Installed .recover base c.cpu := by
  have h := c.entry.plan.screen.loaded
  have image := h.image.1
  rw [c.entry.placement] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩


theorem Call.inputs (c : Call base) : Entry c.info.layout c.info.arg c.cpu :=
  c.entry.plan.screen.entry

#print axioms Plan.screen
#print axioms Post.make
#print axioms Call.code
#print axioms Call.inputs
end Crypto.Kzg.RecoverCellsAndKzgProofs.RISCV64.Native
