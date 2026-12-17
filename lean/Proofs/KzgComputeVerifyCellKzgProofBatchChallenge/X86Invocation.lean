import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Journey
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

/-- Public request bytes and layout, executable profile and loader policy. -/
structure Parameters where
  buffers : Buffers
  request : Request
  variant : Crypto.Kzg.CellChallenge.X86_64.Image
  rom : Region → Prop
  authority : Authority

structure Invocation (base : Address) (p : Parameters) where
  cpu : Cpu
  entry : EntryData cpu p.buffers p.request p.rom
  pc : cpu.rip = base
  code : LoopImage base p.rom p.variant.accelerated p.authority cpu

  df : cpu.flags.df = false
  rights : AccessRights p.buffers (stack cpu) p.rom p.authority
  scope : ScopedAuthority (ownership p.buffers (stack cpu) p.rom) p.authority

variable {base : Address} {p : Parameters}

structure Ambient (i : Invocation base p) where
  memory : Crypto.X86_64.Environment (ownership p.buffers (stack i.cpu) p.rom)

namespace Ambient
variable {i : Invocation base p}

def runtime (e : Ambient i) : Runtime base p.buffers p.request p.rom p.variant.accelerated p.authority :=
  ⟨i.cpu,i.entry,i.code,e.memory,i.rights,i.scope⟩

def start (e : Ambient i) : Point := e.runtime.beginAt

theorem beginning (e : Ambient i) : Beginning e.runtime e.start :=
  ⟨rfl,i.pc⟩


private theorem outer {p : Address} (hp : canonical p = true) :
    p.toNat < 2^47 ∨ 2^64 - 2^47 ≤ p.toNat := by
  simp only [canonical,Bool.or_eq_true,beq_iff_eq] at hp
  rcases hp with hp|hp
  · left
    have eq := congrArg BitVec.toNat hp
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at eq
    change p.toNat / 2^47 = 0 at eq
    have h := (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^47)).mp (show p.toNat / 2^47 < 1 by rw [eq];decide)
    simpa only [one_mul] using h
  · right
    have eq := congrArg BitVec.toNat hp
    rw [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow] at eq
    change p.toNat / 2^47 = 131071 at eq
    exact (Nat.le_div_iff_mul_le (by decide : 0 < 2^47)).mp eq.ge

theorem mapped (_e : Ambient i) : p.buffers.scratch.bytes ≤ 2^62 := by
  by_contra! large
  have valid := i.entry.regions.scratch

  have low : p.buffers.scratch.Contains p.buffers.scratch.base := by
    unfold Region.Contains
    omega
  have first := outer (i.rights.read _ (.inr (.inr (.inl low)))).1
  unfold Region.Valid at valid
  rcases first with left|right
  · have gap : p.buffers.scratch.Contains 140737488355328#64 := by
      change p.buffers.scratch.base.toNat ≤ 140737488355328 ∧
        140737488355328 < p.buffers.scratch.base.toNat + p.buffers.scratch.bytes
      omega
    have bad : canonical 140737488355328#64 = false := by decide
    exact Bool.noConfusion (bad.symm.trans (i.rights.read _ (.inr (.inr (.inl gap)))).1)
  · omega

#print axioms mapped
end Ambient

structure Call (base : Address) where
  config : Parameters
  invocation : Invocation base config
  linked : ∀ e : Ambient invocation, ChildImages e.runtime config.variant

def PublicCall (a c : Call base) : Prop :=
  a.config = c.config ∧ a.invocation.cpu.regs.get .rsp = c.invocation.cpu.regs.get .rsp ∧
  a.invocation.cpu.mem.readSize .q (a.invocation.cpu.regs.get .rsp) = c.invocation.cpu.mem.readSize .q (c.invocation.cpu.regs.get .rsp)

noncomputable def bound (c : Call base) : Nat :=
  192 + (validationBudget c.config.request c.config.variant.accelerated +
    successBudget c.config.variant base (c.invocation.cpu.regs.get .rsp - 72#64)
      c.config.buffers c.config.request)

def Scheduled (c : Call base) (e : Ambient c.invocation) (f : Record) (out : Cpu) : Prop :=
  ∃ z, Execution e.runtime c.config.variant 0 e.start f z ∧ out = z.cpu

theorem paired (a c : Call base) (l : Ambient a.invocation) (h : Ambient c.invocation)
    (same : PublicCall a c) :
    ∃ f z t, Done l.runtime a.config.variant 0 l.start f z ∧
      Done h.runtime c.config.variant 0 h.start f t := by
  cases a with
  | mk p a left =>
    cases c with
    | mk d c right =>
      obtain ⟨cfg,level,link⟩ := same
      change p = d at cfg
      subst d
      exact Done.pair level (left l) (right h) l.mapped 0 0
        l.beginning h.beginning a.df c.df

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
