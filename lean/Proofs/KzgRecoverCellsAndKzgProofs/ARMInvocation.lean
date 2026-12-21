import Proofs.KzgRecoverCellsAndKzgProofs.ARMWrapperPair
import Proofs.HMACSHA256.BorrowedNative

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

open Crypto.Kzg.BatchImages.CellRoutine.ARM64
variable {base : Address}

theorem Plan.screen (p : Plan ctx rom next l v u) : Blocks.Screen ctx.place l v u :=
  p.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.first.validation.check.screen

structure Post (l : Layout) (v : Input) (u t : State) : Prop where
  restored : Blocks.Restored u t
  status : t.readReg64 .x0 = (reference v).1
  capacity : t.readReg64 .x0 = 1 ↔ v.capacity < BatchResult.required 0
  outcome : Rows.Rejected l v u t ∨ Success.Result l v u t

theorem Post.make (h : Rows.Rejected l v u t ∨ Success.Result l v u t) : Post l v u t := by
  have same : t.readReg64 .x0 = (reference v).1 := by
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

structure Admission (base : Address) (i : Public) (s : State) where
  plan : Plan i.program i.rom i.fk i.layout i.arg s
  placement : i.program.place.base = base
  aligned : base.toNat % 4 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0

structure Call (base : Address) where
  info : Public
  cpu : State
  fpcr : BitVec 32
  entry : Admission base info cpu

abbrev Call.Environment (c : Call base) := BorrowEnvironment c.info.program.parent (fun _ => True)

def Call.driver (c : Call base) (env : c.Environment) : Driver c.info.program c.cpu :=
  ⟨env,c.fpcr⟩

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Machine) : Prop :=
  out.fpcr = c.fpcr ∧
    Executed (c.driver env) c.info.rom c.info.fk c.info.arg log out.cpu

noncomputable def Call.bound (c : Call base) := Success.total c.info.arg

structure Call.Result (c : Call base) (out : Machine) : Prop where
  post : Post c.info.layout c.info.arg c.cpu out.cpu
  fpcr : out.fpcr = c.fpcr
  x18 : out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu
  fpsr : out.cpu.fpsr = c.cpu.fpsr
  threadPointer : out.cpu.tpidrEl0 = c.cpu.tpidrEl0

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    (Crypto.Kzg.BatchImages.CellRoutine.ARM64.Calls.program .recover base).CodeLoaded c.cpu.mem := by
  have h := c.entry.plan.screen.loaded
  have image := h.image
  unfold Entrance.Blocks.Installed at image
  rw [c.entry.placement] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩


theorem Call.inputs (c : Call base) : Entry c.info.layout c.info.arg c.cpu :=
  c.entry.plan.screen.entry

#print axioms Plan.screen
#print axioms Post.make
#print axioms Call.code
#print axioms Call.inputs
end Crypto.Kzg.RecoverCellsAndKzgProofs.ARM64.Native
