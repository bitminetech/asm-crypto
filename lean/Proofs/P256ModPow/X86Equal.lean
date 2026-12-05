import Proofs.P256ModPow.X86PublicCall
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.P256.ModPow.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedSchedule)
open Crypto.X25519.Mul.X86_64 (publicEvents)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (toLE)

private theorem events_length (ops : List Instr) (s : Cpu) : (publicEvents ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [publicEvents, List.length_cons, ih]

private theorem product_events_length (ops : List Instr) (s : Cpu) :
    (Crypto.P256.ModMul.X86_64.observe ops s).length = ops.length := by
  induction ops generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [Crypto.P256.ModMul.X86_64.observe, Crypto.Kzg.FrMul.X86_64.observe, List.length_cons, ih]

private def cycleBound := 2 * (5 + Crypto.P256.ModMul.X86_64.code.length) + examineBit.length + latch.length

private theorem site_bound (op : ProductSite) (s : Cpu) : (op.trace s).length = 5 + Crypto.P256.ModMul.X86_64.code.length := by
  have four : (prepare op.squares).length = 4 := by cases op <;> rfl
  simp only [ProductSite.trace, List.length_append, events_length, product_events_length, List.length_singleton, four]

private theorem cycle_bound (s : Cpu) : (cycleTrace s).length ≤ cycleBound := by
  unfold cycleTrace productTrace cycleBound
  simp only [List.length_append, site_bound, events_length]
  split
  · simp only [site_bound]
    omega
  · simp only [List.length_nil]
    omega

attribute [local irreducible] cycleTrace cycle in
private theorem loop_bound (n : Nat) (s : Cpu) : (loopTrace n s).length ≤ n * cycleBound := by
  induction n generalizing s with
  | zero => simp [loopTrace]
  | succ n ih =>
    simp only [loopTrace, List.length_append, Nat.succ_mul]
    have front := cycle_bound s
    have tail := ih (cycle s)
    omega

def stepBound : Nat := enter.length + 256 * cycleBound + leave.length

private theorem Invocation.trace_bound {base : Val} (c : Invocation base) : c.trace.length ≤ stepBound := by
  simp only [trace, stepBound, List.length_append, events_length]
  have steps := loop_bound 256 c.loopStart
  omega

structure Result {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  bytes : toLE 32 (readLimbs out.mem (destination c.cpu).base).value = c.expected
  returns : out.rip = c.cpu.mem.readSize .q (returnSlot c.cpu).base
  stackPointer : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  live : out.ms = none
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(stack c.cpu).Contains p →
    ¬(destination c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p

attribute [local irreducible] Invocation.returned

private structure ReturnABI (before after : Cpu) : Prop where
  returns : after.rip = before.mem.readSize .q (returnSlot before).base
  stackPointer : after.regs.get .rsp = before.regs.get .rsp + 8#64
  live : after.ms = none
  saved : ∀ i : Fin 6, after.regs.get (savedReg i) = before.regs.get (savedReg i)
  platform : platformState after = platformState before

private theorem platform_serial {base : Val} (c : Invocation base) :
    platformState c.returned = platformState c.cpu := c.execution.keeps_platform

private theorem abi_serial {base : Val} (c : Invocation base) : ReturnABI c.cpu c.returned :=
  ⟨c.final_pc, c.final_stack, c.returns.live, c.final_saved, platform_serial c⟩

private theorem assemble {base : Val} (c : Invocation base) (serial : Cpu) (m : Mem)
    (abi : ReturnABI c.cpu serial)
    (bytes : toLE 32 (readLimbs m (destination c.cpu).base).value = c.expected)
    (same : KeepsBorrowed (scopeAt base c.cpu) serial.mem.read m.read)
    (frame : ∀ p, ¬(stack c.cpu).Contains p → ¬(destination c.cpu).Contains p → serial.mem.read p = c.cpu.mem.read p) :
    Result c {serial with mem := m} :=
  ⟨bytes, abi.returns, abi.stackPointer, abi.live, abi.saved, abi.platform,
    fun p held noStack noResult => (same p held).trans (frame p noStack noResult)⟩

private theorem native_result {base : Val} (c : Invocation base) {m : Mem}
    (same : KeepsBorrowed (scopeAt base c.cpu) c.returned.mem.read m.read) :
    Result c {c.returned with mem := m} :=
  assemble c c.returned m (abi_serial c) (c.final_bytes same) same c.final_frame

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule (familyAt base) c.authority env 0 c.cpu c.trace out ∧ Result c out := by
  obtain ⟨m, run, agree⟩ :=
    c.execution.scheduled env c.permissions c.code_held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at run
  exact ⟨_, run, native_result c agree⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := stepBound
  scheduled := fun {base} c env events out => LinkedSchedule (familyAt base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule (familyAt base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := SamePublic

theorem equal_of_extent : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, run, result⟩ := scheduled c env
    have allowed := c.execution.borrowed_accesses c.permissions
    exact ⟨out, c.trace, run, c.trace_bound, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _⟩ := scheduled a envA
    obtain ⟨outB, runB, _⟩ := scheduled b envB
    rw [← Invocation.public_trace same] at runB
    exact ⟨outA, outB, a.trace, a.trace.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro base c env profile events out cost checked
    exact checked.1

namespace p256_mod_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end p256_mod_pow

namespace secp256k1_mod_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := equal_of_extent

end secp256k1_mod_pow

#print axioms p256_mod_pow.equal
#print axioms secp256k1_mod_pow.equal

end Crypto.P256.ModPow.X86_64
