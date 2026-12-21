import Proofs.KzgVerifyBlobKzgProofBatch.RISCVProfileBinding
import Proofs.HMACSHA256.BorrowedNative
import Proofs.KzgVerifyBlobKzgProofBatch.RISCVStatus

set_option autoImplicit false
set_option maxRecDepth 64000
set_option maxHeartbeats 16000000
namespace Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
open Crypto.KzgVerifyBlobKzgProofBatch.Image
open Crypto.Kzg.VerifyBlobKzgProofBatch.Dispatch (Placement)
open Crypto.Baseline (BorrowScope Address Authority)
open Records (Context Events)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort
open Crypto.AES128CTR.RISCV64 (decodeChunk)
open Crypto.BlsG2Uncompress.RISCV64 (Walk TextImage)

open Crypto.BlsClearCofactor.RISCV64 (Ambient Live)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)
open Crypto.Kzg.VerifyImpl.RISCV64.Stages (Log Allowed Grants)
local notation "StagesRun" => Crypto.Kzg.VerifyImpl.RISCV64.Stages.Scheduled

variable {ctx : Context} {s t u : CPU} {e f : Log} {ops : Events}

open Crypto.Kzg.G1Lincomb.RISCV64 (Rom)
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
  ticks : Nat → Nat

abbrev Public.program (i : Public) := records i.context i.scope

structure Admission (base : Address) (i : Public) (s : CPU) where
  plan : Validation.Plan i.scope i.ticks i.context i.rom i.layout i.arg 0 s
  memory : Memory i.program s
  baseEq : i.context.base = base
  profile : i.context.profile = Binding.placement i.context.image
  aligned : base.toNat % 2 = 0
  link : s.reg 1 &&& ~~~(1#64) = s.reg 1
  fit : (⟨base,byteLength (Calls.bytes i.context.profile) + 2⟩ : Region).Valid
  stack : i.context.stack = (frame s).child
  inputs : ∀ j q, (i.layout.source j).Contains q → i.scope.shared q
  exclusive : ∀ q, i.scope.exclusive q ↔ (i.layout.scratch i.arg).Contains q ∨
    i.layout.out.Contains q ∨ (frame s).full.Contains q
  separate : ∀ q, i.scope.shared q → ¬ i.scope.exclusive q
  links : (i.layout.buffers i.arg).Valid i.arg →
    Links i.scope i.context i.arg (i.layout.buffers i.arg)

structure Call (base : Address) where
  info : Public
  cpu : CPU
  entry : Admission base info cpu

variable {base : Address}

structure Call.Environment (c : Call base) extends Ambient c.info.scope where
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu

def Call.Run (c : Call base) (env : c.Environment) (log : Log) (out : CPU) : Prop :=
  ∃ last, Scheduled c.info.program (Callee c.info.program) env.toAmbient 0 env.machine c.cpu log last out ∧
    StateAgrees last out ∧ SystemRegistersAgree env.machine last

noncomputable def Call.bound (c : Call base) :=
  Journey.limit c.info.scope c.info.context (c.info.layout.buffers c.info.arg) c.info.arg.blobs.size

structure Call.Result (c : Call base) (out : CPU) : Prop where
  post : Post c.info.scope c.info.layout c.info.arg c.cpu out
  returned : out.pc = c.cpu.reg 1
  gp : out.reg 3 = c.cpu.reg 3
  tp : out.reg 4 = c.cpu.reg 4

def Call.Same (c d : Call base) : Prop :=
  c.info = d.info ∧ c.cpu.reg 2 = d.cpu.reg 2 ∧ c.cpu.reg 1 = d.cpu.reg 1

theorem Call.code (c : Call base) : c.cpu.pc = base ∧
    Placed.Installed (Binding.placement c.info.context.image) base c.cpu := by
  have access := c.entry.plan.stages.challenge.validation.setup.rights
  have pc : c.cpu.pc = c.info.context.base + 0#64 := access.pc
  have loaded : Placed.Installed c.info.context.profile c.info.context.base c.cpu := access.code
  rw [c.entry.baseEq,c.entry.profile] at loaded
  rw [c.entry.baseEq,BitVec.add_zero] at pc
  exact ⟨pc,loaded⟩

#print axioms Call.code
end Crypto.Kzg.VerifyBlobKzgProofBatch.RISCV64.Native
