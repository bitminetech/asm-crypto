import Proofs.Ed25519ScalarReduce.ARMABI
import Proofs.Ed25519ScalarReduce.ARMEvents
import Proofs.KzgDomain.Qualified.ARMValue

namespace Crypto.Ed25519.ScalarReduce.ARM64

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedSchedule)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs writeLimbs wordAt)
open EthLib.Base.ByteOrder (toLE)

def blockAt (mem : Arm64.Memory) (address : Addr) : Vector UInt8 32 :=
  Vector.ofFn (fun i : Fin 32 => UInt8.ofBitVec (mem.read8 (address + BitVec.ofNat 64 i.val)))

def inputAt (s : Arm64.State) : Vector UInt8 64 :=
  blockAt s.mem (s.readReg64 .x0) ++ blockAt s.mem (s.readReg64 .x0 + 32)

attribute [local irreducible] blockAt readLimbs

theorem blockAt_words (m : Arm64.Memory) (p : Addr) :
    blockAt m p = toLE 32 (readLimbs m p).value := by
  apply Vector.ext
  intro i h
  simpa only [blockAt, Vector.getElem_ofFn] using Crypto.Kzg.Domain.Qualified.ARM64.memory_byte m p ⟨i, h⟩

theorem blockAt_same_cells {m n : Arm64.Memory} (p : Addr)
    (same : ∀ i : Fin 32, m.cells (p + BitVec.ofNat 64 i.val) = n.cells (p + BitVec.ofNat 64 i.val)) :
    blockAt m p = blockAt n p := by
  apply Vector.ext
  intro i bound
  simp only [blockAt, Vector.getElem_ofFn, Arm64.Memory.read8]
  rw [same ⟨i, bound⟩]

attribute [local irreducible] returned afterFinalMultiply finalMultiply

theorem Invocation.returned_output {base : Addr} (call : Invocation base) :
    blockAt (returned call.cpu).mem (outputRegion call.cpu).base = reference (inputAt call.cpu) := by
  obtain ⟨words, memory, encoded⟩ := call.final_output
  rw [call.return_facts.2, blockAt_words, memory, read_written, encoded, inputAt,
    blockAt_words, blockAt_words]
  rfl

theorem Invocation.returned_shared {base : Addr} (call : Invocation base) (p : Addr)
    (outside : ¬ (localsRegion call.cpu).Contains p)
    (notOutput : ¬ (outputRegion call.cpu).Contains p) :
    (returned call.cpu).mem.cells p = call.cpu.mem.cells p := by
  obtain ⟨words, memory, _⟩ := call.final_output
  have unchanged :
      (writeLimbs (finalMultiply call.cpu).mem (outputRegion call.cpu).base words).cells p =
        (finalMultiply call.cpu).mem.cells p :=
    writeWords_outside (finalMultiply call.cpu).mem (outputRegion call.cpu).base (wordAt words) 4 p
      (caller_outside_delta _ call.outputValid p notOutput)
  rw [call.return_facts.2, memory]
  exact unchanged.trans (call.final_setup_shared p outside)

def Invocation.Environment {base : Addr} (call : Invocation base) :=
  BorrowEnvironment (scopeAt base call.cpu) (fun _ => True)

structure Result {base : Addr} (call : Invocation base) (out : Arm64.State) : Prop where
  bytes : blockAt out.mem (outputRegion call.cpu).base = reference (inputAt call.cpu)
  pc : out.pc = call.cpu.readReg64 .lr
  live : out.status = .Running
  result : out.readReg64 .x0 = 0
  abi : ModeledCPUABI call.cpu out
  frame : ∀ p, (scopeAt base call.cpu).protected p → ¬ (localsRegion call.cpu).Contains p →
    ¬ (outputRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

theorem result_transport {base : Addr} (call : Invocation base) (done out : Arm64.State)
    (cpu : CPUProjection done = CPUProjection out)
    (cells : SameCellsOn (scopeAt base call.cpu).protected done.mem out.mem)
    (returnedABI : ModeledCPUABI call.cpu done)
    (returnedFacts : ReturnFacts call.cpu done)
    (output : blockAt done.mem (outputRegion call.cpu).base = reference (inputAt call.cpu))
    (preserved : ∀ p, ¬ (localsRegion call.cpu).Contains p →
      ¬ (outputRegion call.cpu).Contains p → done.mem.cells p = call.cpu.mem.cells p) :
    Result call out := by
  have read (r : Arm64.Reg) : out.readReg64 r = done.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) cpu).symm
  refine ⟨?_, (congrArg Arm64.State.pc cpu).symm.trans returnedFacts.pc,
    (congrArg Arm64.State.status cpu).symm.trans returnedFacts.status,
    (read .x0).trans returnedFacts.result, ?_, ?_⟩
  · trans blockAt done.mem (outputRegion call.cpu).base
    · apply blockAt_same_cells
      intro i
      have owned := caller_region_contains_offset _ call.outputValid i.val i.isLt
      exact (cells _ (.inr (.inr owned))).symm
    · exact output
  · refine ⟨?_, (congrArg Arm64.State.sp cpu).symm.trans returnedABI.stack,
      (congrArg Arm64.State.vregs cpu).symm.trans returnedABI.vectors,
      (congrArg Arm64.State.fpsr cpu).symm.trans returnedABI.fpsr,
      (congrArg Arm64.State.tpidrEl0 cpu).symm.trans returnedABI.threadPointer⟩
    funext i
    exact (read _).trans (congrFun returnedABI.nonvolatile i)
  · intro p held outside notOutput
    exact (cells p held).symm.trans (preserved p outside notOutput)

theorem Invocation.scheduled {base : Addr} (call : Invocation base) (env : call.Environment)
    (permissions : Crypto.HMACSHA256.ARM64.ScopedPermissions (scopeAt base call.cpu) call.cpu.mem) :
    ∃ out, LinkedSchedule (Text.program base) env 0 call.cpu (wholeEvents call.cpu) out ∧
      Result call out ∧
      ∀ event ∈ wholeEvents call.cpu, CallAccess (scopeAt base call.cpu) (observedAccessEvent event) := by
  have native := call.whole_exact_events
  obtain ⟨out, schedule, cpu, cells⟩ := native.scheduled env permissions 0 call.cpu rfl (fun _ _ => rfl)
  have result := result_transport call (returned call.cpu) out cpu cells call.return_abi call.return_facts.1
    call.returned_output call.returned_shared
  exact ⟨out, schedule, result, native.borrowed_accesses permissions⟩

end Crypto.Ed25519.ScalarReduce.ARM64
