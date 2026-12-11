import Proofs.KzgFrToBytes.X86Grants
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Kzg.FrToBytes.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (rangeEvents)
open Crypto.Kzg.FrCanonical.X86_64 (stack locals nestedEntry)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open Crypto.X86_64 (Event ReportedAccess platformState savedReg byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.X86_64.FieldReplay (fetch_loaded)
open Crypto.Keccak256 (byteLength)
open EthLib.Base.ByteOrder (toLE)

def branchEvent (s : Cpu) : Event := ((entered s).rip, call, [⟨true, (entered s).regs.get .rsp - 8#64, 8⟩])

def events {base : Val} (c : Invocation base) (start mul back : List Event) :=
  observations beforeCall c.cpu ++ [branchEvent c.cpu] ++
    (start ++ [Crypto.Kzg.FrCanonical.X86_64.callEvent c.child.cpu] ++ mul ++ back) ++
    observations afterCall (childFinish c)

structure Path {base : Val} (c : Invocation base) (a b d : List Event) : Prop where
  child : Crypto.Kzg.FrCanonical.X86_64.Path c.child a b d
  result : ChildResult c
  linked : LinkedReplay (family base) c.serialAuthority c.cpu (events c a b d) (finished c)

private theorem replay_widen {base : Val} {c : Invocation base}
    {s t : Cpu} {events : List Event} (same : c.child.authority = c.serialAuthority)
    (run : LinkedReplay (family base) c.child.serialAuthority s events t) :
    LinkedReplay (family base) c.serialAuthority s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetch form observed grants _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p h
      exact ⟨(grants.1 p h).1, same ▸ (grants.1 p h).2.1⟩
    · intro a member p h
      have g := grants.2 a member p h
      refine ⟨g.1, ?_⟩
      cases writes : a.write
      · exact same ▸ (show c.child.serialAuthority.readable p by simpa [writes] using g.2).1
      · exact same ▸ (show c.child.serialAuthority.writable p by simpa [writes] using g.2).1

private theorem schedule_widen {base : Val} {c : Invocation base} {env : c.Environment}
    {tick : Nat} {s t : Cpu} {events : List Event}
    (run : LinkedSchedule (family base) c.serialAuthority env tick s events t) :
    LinkedSchedule (family base) c.authority env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetch form observed grants _ ih =>
    refine .step live fetch form observed ⟨?_, ?_⟩ ih
    · intro p h
      exact ⟨(grants.1 p h).1, (grants.1 p h).2.1⟩
    · intro a member p h
      have g := grants.2 a member p h
      refine ⟨g.1, ?_⟩
      cases writes : a.write
      · exact (show c.serialAuthority.readable p by simpa [writes] using g.2).1
      · exact (show c.serialAuthority.writable p by simpa [writes] using g.2).1

set_option maxRecDepth 18000 in
set_option maxHeartbeats 5500000 in
theorem Invocation.native_path {base : Val} (c : Invocation base) : ∃ a b d, Path c a b d := by
  obtain ⟨a, b, d, child, result⟩ := c.child_path
  have initial : c.cpu.rip = base + BitVec.ofNat 64 0 := by simpa using c.pc
  have ready := entry_facts c.cpu c.live
  have complete : (Crypto.ChaCha20.X86_64.execute beforeCall c.cpu).ms = none :=
    (congrArg Cpu.ms (entry_effect _ c.live)).trans ready.live
  have pre := fragment_replay prefix_checked initial (c.images .wrapper) c.wrapper_code
    (fun e seen access present => c.before_grants seen present) complete
  rw [entry_effect _ c.live] at pre
  have site : (entered c.cpu).rip = base + BitVec.ofNat 64 x86CallOffset :=
    ready.pc.trans (congrArg (· + 21#64) c.pc)
  have callImage := pre.keeps_code c.wrapper_code (c.images .wrapper)
  have actual := fetch_loaded callImage site (by decide) call_decodes
  have edge : LinkedReplay (family base) c.serialAuthority (entered c.cpu) [branchEvent c.cpu] (called c.cpu) := by
    refine @LinkedReplay.step Image (family base) c.serialAuthority (entered c.cpu) (called c.cpu) .wrapper call [] _
      ready.live ?_ (.branch _) ?_ c.branch_grants (.nil _)
    · exact actual
    · rfl
  have childRun := lift_child child.linked
  have nested : LinkedReplay (family base) c.serialAuthority c.child.cpu
      (a ++ [Crypto.Kzg.FrCanonical.X86_64.callEvent c.child.cpu] ++ b ++ d) (childFinish c) := by
    exact replay_widen (show c.child.authority = c.serialAuthority from rfl) childRun
  have joint := (pre.append edge).append nested
  have finalCode := joint.keeps_code c.wrapper_code (c.images .wrapper)
  have suffix := fragment_replay suffix_checked (c.child_return result).1 finalCode c.wrapper_code
    (fun e seen access present => c.after_grants result seen present) (c.return_facts result).live
  exact ⟨a, b, d, child, result, joint.append suffix⟩

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  returnStatus : out.regs.get .rax = 0
  bytes : toLE 32 (readLimbs out.mem (outputRegion c.cpu).base).value =
    referenceBytes (toLE 32 (readLimbs c.cpu.mem (inputRegion c.cpu).base).value)
  pc : out.rip = c.cpu.mem.readSize .q (stack c.cpu)
  stack : out.regs.get .rsp = stack c.cpu + 8#64
  live : out.ms = none
  saved : ∀ r : Fin 6, out.regs.get (savedReg r) = c.cpu.regs.get (savedReg r)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scope base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
private theorem transport {base : Val} {c : Invocation base} {a b d : List Event} (path : Path c a b d)
    {memory : Mem} (held : KeepsBorrowed (scope base c.cpu) (finished c).mem.read memory.read) :
    Result c {(finished c) with mem := memory} := by
  have ret := c.return_facts path.result
  refine ⟨ret.returnStatus, ?_, ret.pc, ret.stack, ret.live, ret.saved, path.linked.keeps_platform, ?_⟩
  · have word (off : Nat) (fits : off + 8 ≤ 32) :
        memory.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 off) =
          (finished c).mem.readSize .q ((outputRegion c.cpu).base + BitVec.ofNat 64 off) := by
      apply Mem.readN_congr _ _ _ 8
      intro i byte
      apply held
      apply Or.inr
      apply Or.inr
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.outputValid _ (by change off + i < 32; omega)
    have words : readLimbs memory (outputRegion c.cpu).base = readLimbs (finished c).mem (outputRegion c.cpu).base := by
      have zero := word 0 (by decide)
      simp only [BitVec.add_zero] at zero
      simp only [readLimbs, ← byteView_read64]
      rw [zero, word 8 (by decide), word 16 (by decide), word 24 (by decide)]
    change toLE 32 (readLimbs memory (outputRegion c.cpu).base).value = _
    rw [words]
    exact c.encoded_bytes path.result
  · intro p inside outside
    exact (held p inside).trans (path.linked.keeps_unwritable p (fun writes => outside (c.serialScope.write p writes)))

def SamePublic {base : Val} (a b : Invocation base) : Prop :=
  stack a.cpu = stack b.cpu ∧ (inputRegion a.cpu).base = (inputRegion b.cpu).base ∧
    (outputRegion a.cpu).base = (outputRegion b.cpu).base ∧
    a.cpu.mem.readSize .q (stack a.cpu) = b.cpu.mem.readSize .q (stack b.cpu)

theorem public_trace {base : Val} {a b : Invocation base} (same : SamePublic a b)
    {firstA mulA tailA firstB mulB tailB : List Event}
    (l : Path a firstA mulA tailA) (r : Path b firstB mulB tailB) :
    events a firstA mulA tailA = events b firstB mulB tailB := by
  have loc : locals a.cpu = locals b.cpu := congrArg (· - 88#64) same.1
  have callStack : nestedEntry a.cpu = nestedEntry b.cpu := congrArg (· - 96#64) same.1
  have setup : Crypto.Kzg.FrCanonical.X86_64.SamePublic a.child b.child := by
    refine ⟨a.ready.stack.trans (callStack.trans b.ready.stack.symm), ?_, ?_, ?_⟩
    · exact a.ready.source.trans (same.2.1.trans b.ready.source.symm)
    · exact a.ready.destination.trans (loc.trans b.ready.destination.symm)
    · exact (child_link a).trans (child_link b).symm
  have nested := Crypto.Kzg.FrCanonical.X86_64.public_trace setup l.child r.child
  have edge : branchEvent a.cpu = branchEvent b.cpu := by
    unfold branchEvent
    have aa := entry_facts a.cpu a.live
    have bb := entry_facts b.cpu b.live
    rw [aa.pc, bb.pc, a.pc, b.pc, aa.stack, bb.stack, loc]
  have first : observations beforeCall a.cpu = observations beforeCall b.cpu := by
    rw [prefix_events _ a.live, prefix_events _ b.live, a.pc, b.pc, same.1]
  have last : observations afterCall (childFinish a) = observations afterCall (childFinish b) := by
    obtain ⟨pa, sa, _, oa⟩ := a.child_return l.result
    obtain ⟨pb, sb, _, ob⟩ := b.child_return r.result
    rw [suffix_events _ (a.encoding_input l.result), suffix_events _ (b.encoding_input r.result), pa, pb,
      show stack (childFinish a) = locals a.cpu from sa, show stack (childFinish b) = locals b.cpu from sb, loc,
      oa, ob, same.2.2.1]
  rw [events, events, first, edge, nested, last]

private theorem observation_count (ops : List Instr) (s : Cpu) : (observations ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i tail ih => simp only [observations, rangeEvents, List.length_cons, ih]

def stepBound : Nat := beforeCall.length + 1 + Crypto.Kzg.FrCanonical.X86_64.stepBound + afterCall.length

private theorem run_call {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path c a b d ∧
      LinkedSchedule (family base) c.authority env 0 c.cpu (events c a b d) out ∧
      (events c a b d).length ≤ stepBound ∧ Result c out ∧
      ∀ e ∈ events c a b d, CallAccess (scope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨a, b, d, path⟩ := c.native_path
  have own (r : Image) (j : Nat) (within : j < byteLength r.bytes) :
      (scope base c.cpu).protected (r.address base + BitVec.ofNat 64 j) :=
    .inl (.inl ⟨r, caller_region_contains_offset _ (c.imageValid r) j within⟩)
  obtain ⟨m, execution, same⟩ := path.linked.scheduled env c.serialScope own 0 c.cpu.mem (fun _ _ => rfl)
  have initial : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [initial] at execution
  have bound : (events c a b d).length ≤ stepBound := by
    simp only [events, List.length_append, List.length_singleton, observation_count, path.child.wrapper.event_count,
      path.child.inner.event_count, path.child.tail.event_count, stepBound, Crypto.Kzg.FrCanonical.X86_64.stepBound, Nat.le_refl]
  exact ⟨_, a, b, d, path, schedule_widen execution, bound, transport path same, path.linked.borrowed_accesses c.serialScope⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (family base) c.authority env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (family base) c.authority env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := SamePublic

namespace kzg_fr_to_bytes

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, a, b, d, _, ran, bound, result, allowed⟩ := run_call c env
    exact ⟨out, _, ran, bound, result, fun e seen access member => (List.mem_singleton.mp member).symm ▸ allowed e seen⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, a₀, a₁, a₂, left, runA, _, _, _⟩ := run_call a envA
    obtain ⟨outB, b₀, b₁, b₂, right, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace same left right] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_to_bytes
end Crypto.Kzg.FrToBytes.X86_64
