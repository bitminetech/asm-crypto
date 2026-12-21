import Proofs.KzgVerifyBlobKzgProofBatch.ARMProfileBinding
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgVerifyBlobKzgProofBatch.ARMStatus

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Arm64 (State)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.Kzg.FrPow.ARM64 (FramedSchedule modelStep modelEnvironment lift_schedule)
open Crypto.BlsG1Mul.ARM64.Standard (scheduled_owned)

local notation "Machine" => Crypto.ARM64.CallFrame.State


variable {ctx : Context} {s t u : State} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.ARM64 (Rom)
open Initial (records)
open Initialize (frame first)

open Crypto.Baseline (Region)
open Crypto.Keccak256 (byteLength)


structure Public where
  context : Validation.Context
  layout : Caller.Layout
  arg : Input
  scope : BorrowScope
  rom : Rom

abbrev Public.program (i : Public) := records i.context i.scope

structure Admission (base : Address) (i : Public) (s : State) where
  plan : Validation.Plan i.scope i.context i.rom i.layout i.arg 0 s
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  aligned : base.toNat % 4 = 0
  link : (s.readReg64 .lr).toNat % 4 = 0
  fit : (⟨base,byteLength arm64Instructions⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q

structure Call (base : Address) where
  info : Public
  cpu : State
  fpcr : BitVec 32
  entry : Admission base info cpu

variable {base : Address}

abbrev Call.Environment (c : Call base) := BorrowEnvironment c.info.scope (fun _ => True)

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : Machine) : Prop :=
  Scheduled c.info.program (Callee c.info.program) env 0 ⟨c.cpu,c.fpcr⟩ log out

noncomputable def Call.bound (c : Call base) :=
  Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size

structure Call.Result (c : Call base) (out : Machine) : Prop where
  post : Post c.info.scope c.info.layout c.info.arg c.cpu out.cpu
  live : out.cpu.status = .Running
  fpcr : out.fpcr = c.fpcr
  x18 : out.cpu.readReg64 .x18 = c.cpu.readReg64 .x18
  vectors : Crypto.ARM64.SHA.PreservedVectors c.cpu out.cpu
  fpsr : out.cpu.fpsr = c.cpu.fpsr
  threadPointer : out.cpu.tpidrEl0 = c.cpu.tpidrEl0

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.sp = d.cpu.sp ∧ c.cpu.readReg64 .lr = d.cpu.readReg64 .lr

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    (Calls.program (Binding.placement c.info.context.image) base).CodeLoaded c.cpu.mem := by
  have access := c.entry.plan.stages.challenge.validation.setup.rights
  have pc : c.cpu.pc = c.info.context.base + 0#64 := access.pc
  have loaded : (Calls.program c.info.context.profile c.info.context.base).CodeLoaded c.cpu.mem := access.image
  rw [c.entry.baseEq,c.entry.profile] at loaded
  rw [c.entry.baseEq,BitVec.add_zero] at pc
  exact ⟨pc,loaded⟩

#print axioms Call.code
end Crypto.Kzg.VerifyBlobKzgProofBatch.ARM64.Native
