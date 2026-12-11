import Proofs.X25519.X86BoundaryReplay
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event Environment ReportedAccess byteView byteView_read platformState)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Invert.ARM64 (readWords_of_cells)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  value : (out.regs.get .rax, (memoryWords out (call.cpu.regs.get .rdx)).bytes) =
    let expected := referenceResult (scalarWords call.cpu).bytes (coordinateWords call.cpu).bytes
      (memoryWords call.cpu (call.cpu.regs.get .rdx)).bytes
    (BitVec.ofNat 64 expected.1.code, expected.2)
  stack : out.regs.get .rsp = call.cpu.regs.get .rsp + 8#64
  pc : out.rip = call.cpu.mem.readSize .q (call.cpu.regs.get .rsp)
  saved : ∀ j : Fin 6, out.regs.get (Crypto.X86_64.savedReg j) = call.cpu.regs.get (Crypto.X86_64.savedReg j)
  live : out.ms = none
  platform : platformState out = platformState call.cpu
  frame : ∀ p, (scopeOf base call.cpu).protected p → ¬(allocation call.cpu).Contains p →
    ¬(outputRegion call.cpu).Contains p → out.mem.read p = call.cpu.mem.read p

private theorem native_result_preserved {base : Val} (c : Invocation base) {serial : Cpu} {m : Mem}
    (native : ScalarResult c serial) (platform : platformState serial = platformState c.cpu)
    (preserved : KeepsBorrowed (scopeOf base c.cpu) serial.mem.read m.read) :
    Result c {serial with mem := m} := by
  have bytes : memoryWords {serial with mem := m} (c.cpu.regs.get .rdx) =
      memoryWords serial (c.cpu.regs.get .rdx) := by
    rw [words_byteView, words_byteView]
    apply readWords_of_cells
    intro j hj
    let p := c.cpu.regs.get .rdx + BitVec.ofNat 64 j
    have inside : (outputRegion c.cpu).Contains p := caller_region_contains_offset _ c.outputValid j hj
    have eq := preserved p (Or.inr (Or.inr inside))
    simp only [byteView, Arm64.Memory.ofFn]
    exact congrArg (fun value => some (none, value)) eq
  refine ⟨?_, native.stack, native.pc, native.saved, native.live, platform, ?_⟩
  · rw [bytes]
    exact native.value
  · intro p held stack output
    exact (preserved p held).trans (native.frame p stack output)

def Invocation.Env {base : Val} (call : Invocation base) := Environment (scopeOf base call.cpu)

private theorem scheduled_result {base : Val} (call : Invocation base) (env : call.Env)
    {s : Cpu} {events : List Event} (replay : NativeReplay base (scopeOf base call.cpu) call.authority call.cpu events s)
    (native : ScalarResult call s) :
    ∃ out, Schedule base call.authority env 0 call.cpu events out ∧ Result call out := by
  obtain ⟨m, schedule, kept⟩ := replay.schedule call.permissions env 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : ({call.cpu with mem := call.cpu.mem} : Cpu) = call.cpu := by cases call.cpu; rfl
  rw [entry] at schedule
  exact ⟨_, schedule, native_result_preserved call native replay.platform kept⟩

def instructionBound : Nat := 1400000

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Env
  Profile := fun _ => (Event) → Nat
  scope := fun {base} call => scopeOf base call.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => instructionBound
  scheduled := fun {base} call env events out => Schedule base call.authority env 0 call.cpu events out
  costed := fun {base} call env weight events out cost =>
    Schedule base call.authority env 0 call.cpu events out ∧ cost = (events.map weight).sum
  samePublic := Invocation.publiclyAgrees

namespace x25519

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  apply specification.equal
  · intro base call env
    have same : call.publiclyAgrees call := ⟨rfl, rfl⟩
    obtain ⟨_, _, events, native, _, result, _, bound⟩ := boundary_paired call call same
    obtain ⟨out, run, confirmed⟩ := scheduled_result call env native result
    exact ⟨out, events, run, bound, confirmed, fun event hit access chosen =>
      (List.mem_singleton.mp chosen).symm ▸ native.borrowed call.permissions event hit⟩
  · intro base a b envA envB same weight
    obtain ⟨_, _, events, nativeA, nativeB, resultA, resultB, _⟩ := boundary_paired a b same
    obtain ⟨outA, runA, _⟩ := scheduled_result a envA nativeA resultA
    obtain ⟨outB, runB, _⟩ := scheduled_result b envB nativeB resultB
    exact ⟨outA, outB, events, (events.map weight).sum, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩
  · intro _
    exact fun _ => 1
  · intro base call env profile events out cost run
    exact run.1

end x25519

end Crypto.X25519.Ladder.X86_64
