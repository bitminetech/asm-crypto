import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.ARMJourney
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.Kzg.ExtendedCells.ARM64 (FixedCPU)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ARM64.Imported (InstructionObservation observedAccessEvent)

/-- Public request bytes and layout, executable profile and loader policy. -/
structure Parameters where
  buffers : Buffers
  request : Request
  variant : Crypto.Kzg.CellChallenge.ARM64.Image
  rom : Region → Prop

structure Invocation (base : Address) (p : Parameters) where
  cpu : State
  entry : EntryData cpu p.buffers p.request p.rom
  pc : cpu.pc = base
  code : LoopImage base p.rom cpu
  rights : AccessRights p.buffers (stack cpu) p.rom cpu

  live : cpu.status = .Running
  /-- Unprivileged mappings have a bounded virtual address range. -/
  addressSpace : ∀ a, p.buffers.scratch.Contains a → a.toNat < 2^62

variable {base : Address} {p : Parameters}

structure Ambient (i : Invocation base p) where
  memory : BorrowEnvironment (ownership p.buffers (stack i.cpu) p.rom) (fun _ => True)
  fpcr : BitVec 32

namespace Ambient
variable {i : Invocation base p}

def runtime (e : Ambient i) : Runtime base p.buffers p.request p.rom :=
  ⟨i.cpu,i.entry,i.rights,i.code,e.memory⟩

def start (e : Ambient i) : Point := e.runtime.beginAt

theorem beginning (e : Ambient i) : Beginning e.runtime e.start :=
  ⟨rfl,i.pc,i.live⟩


theorem mapped (_e : Ambient i) : p.buffers.scratch.bytes ≤ 2^62 := by
  by_contra! large
  have valid := i.entry.regions.scratch
  have high := caller_region_contains_offset _ valid (2^62) large
  have bound := i.addressSpace _ high

  unfold Region.Valid at valid
  rw [BitVec.toNat_add,BitVec.toNat_ofNat] at bound
  omega

#print axioms mapped
end Ambient

structure Call (base : Address) where
  config : Parameters
  invocation : Invocation base config
  linked : ∀ e : Ambient invocation, ChildImages e.runtime config.variant

def PublicCall (a c : Call base) : Prop :=
  a.config = c.config ∧ a.invocation.cpu.sp = c.invocation.cpu.sp ∧
  a.invocation.cpu.readReg64 .lr = c.invocation.cpu.readReg64 .lr

noncomputable def bound (c : Call base) : Nat :=
  192 + (validationBudget c.config.request +
    successBudget c.config.variant base (c.invocation.cpu.sp - 96#64)
      c.config.buffers c.config.request)

def Scheduled (c : Call base) (e : Ambient c.invocation) (f : Record) (out : State) : Prop :=
  ∃ z, Execution e.runtime c.config.variant e.fpcr 0 e.start f z ∧ out = z.cpu

theorem paired (a c : Call base) (l : Ambient a.invocation) (h : Ambient c.invocation)
    (same : PublicCall a c) :
    ∃ f z t, Done l.runtime a.config.variant l.fpcr 0 l.start f z ∧
      Done h.runtime c.config.variant h.fpcr 0 h.start f t := by
  cases a with
  | mk p a left =>
    cases c with
    | mk d c right =>
      obtain ⟨cfg,level,link⟩ := same
      change p = d at cfg
      subst d
      exact Done.pair level (left l) (right h) l.mapped l.fpcr h.fpcr 0 0
        l.beginning h.beginning link

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.ARM64
