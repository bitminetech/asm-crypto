import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.RISCVJourney
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Instruction reg_advance reg_put pc_advance reg_zero)
open Crypto.X25519.Invert.RISCV64 (Op scalar)
open Crypto.Kzg.FrInverse.RISCV64 (run)

open Crypto.Baseline (Address Region Authority AccessEvent EnvironmentAccess)
open Iteration (Record record)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.RISCV64.SailPort
open Crypto.KzgValidateG1.RISCV64 (Event)

/-- Public request bytes and layout, executable profile and loader policy. -/
structure Parameters where
  buffers : Buffers
  request : Request
  variant : Crypto.Kzg.CellChallenge.RISCV64.Image
  rom : Region → Prop

structure Invocation (base : Address) (p : Parameters) where
  cpu : CPU
  entry : EntryData cpu p.buffers p.request p.rom
  pc : cpu.pc = base
  code : LoopImage base p.rom cpu
  rights : AccessRights p.buffers (stack cpu) p.rom cpu

variable {base : Address} {p : Parameters}

structure Ambient (i : Invocation base p) where
  memory : Crypto.RISCV64.MemorySchedule (ownership p.buffers (stack i.cpu) p.rom).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ k v, EnvironmentAccess (ownership p.buffers (stack i.cpu) p.rom) (event k v)
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine i.cpu
  ram : ∀ a, (ownership p.buffers (stack i.cpu) p.rom).protected a → RAMWindow a 1

namespace Ambient
variable {i : Invocation base p}

def runtime (e : Ambient i) : Runtime base p.buffers p.request p.rom :=
  ⟨i.cpu,i.entry,i.rights,i.code,e.memory,e.event,e.permitted,e.ram⟩

def start (e : Ambient i) : Point := e.runtime.beginAt e.machine

theorem beginning (e : Ambient i) : Beginning e.runtime e.start :=
  ⟨rfl,i.pc,e.board,e.initial⟩


theorem mapped (e : Ambient i) : p.buffers.scratch.bytes ≤ 2^62 := by
  by_contra! large
  have valid := i.entry.regions.scratch
  have high := caller_region_contains_offset _ valid (2^62) large
  have bound := (e.ram _ (.inr (.inr (.inl high)))).2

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
  a.config = c.config ∧ a.invocation.cpu.reg 2#5 = c.invocation.cpu.reg 2#5 ∧
  a.invocation.cpu.reg 1#5 = c.invocation.cpu.reg 1#5

noncomputable def bound (c : Call base) : Nat :=
  192 + (validationBudget c.config.request +
    successBudget c.config.variant base (c.invocation.cpu.reg 2#5 - 112#64)
      c.config.buffers c.config.request)

inductive BeforeReturn (c : Call base) (e : Ambient c.invocation) : Record → Point → Prop
  | early {f z} (opening : Prefix e.runtime 0 e.start f z) :
      BeforeReturn c e f z
  | full {f g y z} (opening : Prefix e.runtime 0 e.start f y)
      (body : BodyPath e.runtime c.config.variant f.length y g z) :
      BeforeReturn c e (f ++ g) z

/-- Connect the complete prefix to the final Sail retirements at the same machine,
CPU and schedule offset. -/
def Scheduled (c : Call base) (e : Ambient c.invocation) (f : Record) (out : CPU) : Prop :=
  ∃ (before : Record) (z : Point) (site : ReturnSite) (m : Machine),
    f = before ++ record ((Block.leave site).trace z.cpu) ∧
    BeforeReturn c e before z ∧ Located base (.leave site) z.cpu ∧
    SailWrapper e.memory before.length z.machine z.cpu ((Block.leave site).trace z.cpu) m out ∧
    StateAgrees m out ∧ SystemRegistersAgree z.machine m

theorem scheduled (c : Call base) (e : Ambient c.invocation) {f : Record} {t : Point}
    (path : Execution e.runtime c.config.variant 0 e.start f t) : Scheduled c e f t.cpu := by
  cases path with
  | @early g z _ site opening pc close =>
    refine ⟨g,z,site,_,rfl,.early opening,pc,?_,close.2.2.2,close.2.2.1⟩
    simpa only [Nat.zero_add] using close.1
  | @full g k y z _ site opening body pc close =>
    rw [Nat.zero_add] at body
    refine ⟨g ++ k,z,site,_,(List.append_assoc ..).symm,.full opening body,pc,?_,
      close.2.2.2,close.2.2.1⟩
    rw [List.length_append]
    simpa only [Nat.zero_add] using close.1

#print axioms scheduled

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
        l.beginning h.beginning

#print axioms paired
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.RISCV64
