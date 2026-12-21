import Proofs.KzgVerifyBlobKzgProofBatch.X86ProfileBinding
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgVerifyBlobKzgProofBatch.X86Status

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open X86
open Crypto.Baseline (KeepsBorrowed)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsClearCofactor.X86_64 (Permits)



variable {ctx : Context} {s t u : Cpu} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.X86_64 (Rom)
open Initial (records)
open Initialize (frame first)
variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (hasADX)

structure Public where
  context : Validation.Context
  layout : Caller.Layout
  arg : Input
  scope : BorrowScope
  rom : Rom

abbrev Public.program (i : Public) := records i.context i.scope

structure Admission (base : Address) (i : Public) (s : Cpu) where
  plan : Validation.Plan i.scope i.context i.rom i.layout i.arg 0 s
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  feature : i.context.adx = hasADX
  sha : i.context.image.accelerated = i.context.adx
  direction : s.flags.df = false
  fit : (⟨base,byteLength (Calls.bytes i.context.adx i.context.profile)⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q
  links : (i.layout.buffers i.arg).Valid i.arg →
    Links i.scope i.context i.arg (i.layout.buffers i.arg)

structure Call (base : Address) where
  info : Public
  cpu : Cpu
  entry : Admission base info cpu

variable {base : Address}

abbrev Call.Environment (c : Call base) := Crypto.X86_64.Environment c.info.scope

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Cpu) : Prop :=
  Scheduled c.info.program (Callee c.info.program) env 0 c.cpu log out

noncomputable def Call.bound (c : Call base) :=
  Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size

structure Call.Result (c : Call base) (out : Cpu) : Prop where
  post : Post c.info.scope c.info.layout c.info.arg c.cpu out
  live : out.ms = none
  platform : Crypto.X86_64.SHA.stablePlatform out = Crypto.X86_64.SHA.stablePlatform c.cpu

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.regs.get .rsp = d.cpu.regs.get .rsp ∧
    c.cpu.mem.readSize .q (c.cpu.regs.get .rsp) = d.cpu.mem.readSize .q (d.cpu.regs.get .rsp)

theorem Call.code (c : Call base) : c.cpu.rip = base ∧
    Crypto.X86_64.FieldReplay.loaded (Calls.bytes hasADX (Binding.placement c.info.context.image)) base c.cpu := by
  have access := c.entry.plan.stages.challenge.validation.setup.rights
  have pc : c.cpu.rip = c.info.context.base + 0#64 := access.pc
  have loaded : Crypto.X86_64.FieldReplay.loaded (Calls.bytes c.info.context.adx c.info.context.profile) c.info.context.base c.cpu := access.image
  rw [c.entry.baseEq,c.entry.profile,c.entry.feature] at loaded
  rw [c.entry.baseEq,BitVec.add_zero] at pc
  exact ⟨pc,loaded⟩

#print axioms Call.code
end Crypto.Kzg.VerifyBlobKzgProofBatch.X86_64.Native
