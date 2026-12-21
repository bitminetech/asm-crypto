import Proofs.KzgRecoverCellsAndKzgProofs.X86WrapperPair
import Proofs.HMACSHA256.BorrowedNative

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

open Crypto.Kzg.BatchImages.CellRoutine.X86_64
open Crypto.BlsG2Double.X86_64 (FeatureProfile)
variable [FeatureProfile]
variable {base : Address}

omit [FeatureProfile] in
theorem Plan.screen (p : Plan ctx rom next l v u) : Blocks.Screen ctx.place l v u :=
  p.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.prior.first.validation.check.screen

structure Post (l : Layout) (v : Input) (u t : Cpu) : Prop where
  restored : Blocks.Restored u t
  status : t.regs.get .rax = (reference v).1
  capacity : t.regs.get .rax = 1 ↔ v.capacity < BatchResult.required 0
  outcome : Rows.Rejected l v u t ∨ Success.Result l v u t

omit [FeatureProfile] in
theorem Post.make (h : Rows.Rejected l v u t ∨ Success.Result l v u t) : Post l v u t := by
  have same : t.regs.get .rax = (reference v).1 := by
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

structure Admission (base : Address) (i : Public) (s : Cpu) where
  plan : Plan i.program i.rom i.fk i.layout i.arg s
  placement : i.program.place.base = base
  feature : i.program.place.adx = FeatureProfile.accelerated
  direction : s.flags.df = false
  fit : (⟨base,Crypto.Keccak256.byteLength (Calls.bytes i.program.place.adx .recover)⟩ : Region).Valid

structure Call (base : Address) where
  info : Public
  cpu : Cpu
  entry : Admission base info cpu

abbrev Call.Environment (c : Call base) := Crypto.X86_64.Environment c.info.program.parent

def Call.driver (c : Call base) (env : c.Environment) : Driver c.info.program c.cpu :=
  ⟨env⟩

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Cpu) : Prop :=
  Executed (c.driver env) c.info.rom c.info.fk c.info.arg log out

noncomputable def Call.bound (c : Call base) := Success.total c.info.arg

structure Call.Result (c : Call base) (out : Cpu) : Prop where
  post : Post c.info.layout c.info.arg c.cpu out
  platform : Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

theorem Call.code (c : Call base) : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes FeatureProfile.accelerated .recover) base c.cpu := by
  have h := c.entry.plan.screen.loaded
  have image := h.image
  unfold Entrance.Blocks.Installed at image
  rw [c.entry.placement,c.entry.feature] at image
  exact ⟨h.pc.trans c.entry.placement,image⟩


theorem Call.inputs (c : Call base) : Entry c.info.layout c.info.arg c.cpu :=
  c.entry.plan.screen.entry

#print axioms Plan.screen
#print axioms Post.make
#print axioms Call.code
#print axioms Call.inputs
end Crypto.Kzg.RecoverCellsAndKzgProofs.X86_64.Native
