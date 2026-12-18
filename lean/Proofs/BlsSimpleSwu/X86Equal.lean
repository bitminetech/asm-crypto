import Proofs.BlsSimpleSwu.X86Schedule

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.X86_64 (Environment ReportedAccess platformState)
open Crypto.HMACSHA256 (BorrowedNative)
variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure Result (c : Invocation fast base) (out : Cpu) : Prop where
  status : out.regs.get .rax = status (parameter c.cpu)
  returned : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  live : out.ms = none
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i, out.regs.get (Crypto.X86_64.savedReg i) = c.cpu.regs.get (Crypto.X86_64.savedReg i)
  resultPoint : ∀ p, reference (parameter c.cpu) = some p → pointValue c.cpu out = p
  rejected : reference (parameter c.cpu) = none →
    ∀ p, (output c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope fast base c.cpu).shared p → out.mem.read p = c.cpu.mem.read p

theorem held_point (c : Invocation fast base) (m n : Mem)
    (keep : KeepsBorrowed (scope fast base c.cpu) m.read n.read) :
    readPoint n (output c.cpu).base = readPoint m (output c.cpu).base := by
  have limb (k : Nat) (fits : k + 96 ≤ (output c.cpu).bytes) :
      readFp2 (byteView n) (regionSlice (output c.cpu) k 96).base =
      readFp2 (byteView m) (regionSlice (output c.cpu) k 96).base := by
    apply BlsFp6Neg.fp2_bytes_agree _ _ (regionSlice_valid _ k 96 c.outputValid fits)
    intro p hit
    have same := keep p (.inr (.inl (regionSlice_inside _ k 96 c.outputValid fits p hit)))
    simp only [byteView,Arm64.Memory.ofFn,same]
  have x := limb 0 (by change 96 ≤ 192; decide)
  have y := limb 96 (by change 192 ≤ 192; decide)
  simp only [regionSlice,BitVec.add_zero] at x y
  rw [readPoint,readPoint,x,y]

theorem realize (c : Invocation fast base) (env : Environment (scope fast base c.cpu))
    (path : Path fast base c.authority c.cpu ev t) (post : SerialResult c.cpu t) :
    ∃ out, Scheduled fast base c.authority env 0 c.cpu ev out ∧ Result c out ∧
      ∀ e ∈ ev, CallAccess (scope fast base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m,run,held⟩ := path.scheduled env c.permissions 0 c.cpu.mem (.refl _ _)
  refine ⟨{t with mem := m},run,⟨post.status,post.returned,post.live,post.stack,post.saved,?_,?_,path.platform,?_⟩,
    path.borrowed c.permissions⟩
  · intro p hit
    exact (held_point c _ _ held).trans (post.resultPoint p hit)
  · intro miss p hit
    exact (held p (.inr (.inl hit))).trans (post.rejected miss p hit)
  · intro p hit
    exact (held p (.inl hit)).trans (post.frame p (fun x => c.separate p (.inr x) hit)
      (fun x => c.separate p (.inl x) hit))

def specification (fast : Bool) : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation fast
  Environment := fun {base} c => Environment (scope fast base c.cpu)
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope fast base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env := env.permitted
  result := Result
  stepBound := fun _ => pairedBound fast
  scheduled := fun {base} c env events out => Scheduled fast base c.authority env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled fast base c.authority env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic := fun a b => SamePublic a.cpu b.cpu

theorem profile_equal (fast : Bool) : Stateless.Equal (specification fast).requirements := by
  refine (specification fast).equal ?_ ?_ (fun _ _ => 1) (fun execution => execution.1)
  · intro base c env
    obtain ⟨events, _, _, limit, run, _, result, _⟩ :=
      paired_serial c.toFinishing c.toFinishing ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩
    obtain ⟨out, schedule, checked, allowed⟩ := realize c env run result
    exact ⟨out, events, schedule, limit, checked,
      fun event hit access member => (List.mem_singleton.mp member).symm ▸ allowed event hit⟩
  · intro base a b envA envB same profile
    obtain ⟨events, _, _, _, runA, runB, resultA, resultB⟩ := paired_serial a.toFinishing b.toFinishing same
    obtain ⟨outA, left, _, _⟩ := realize a envA runA resultA
    obtain ⟨outB, right, _, _⟩ := realize b envB runB resultB
    exact ⟨outA, outB, events, (events.map profile).sum, ⟨left, rfl⟩, ⟨right, rfl⟩⟩

namespace bls_simple_swu

def requirements : Stateless.Requirements := (specification false).requirements

theorem equal : Stateless.Equal requirements := profile_equal false

end bls_simple_swu

namespace ADX.bls_simple_swu

def requirements : Stateless.Requirements := (specification true).requirements

theorem equal : Stateless.Equal requirements := profile_equal true

end ADX.bls_simple_swu

#print axioms held_point
#print axioms realize
#print axioms profile_equal
#print axioms bls_simple_swu.equal
#print axioms ADX.bls_simple_swu.equal

end Crypto.BlsSimpleSwu.X86_64
