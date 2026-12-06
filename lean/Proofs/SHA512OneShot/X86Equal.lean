import Proofs.SHA512OneShot.X86WholeTrace
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks sha512)
open Crypto.X86_64 (Event Environment ReportedAccess platformState savedReg)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.ARM64.Imported (caller_region_contains_offset)

structure Invocation (base : Val) where
  cpu : Cpu
  message : ByteList
  extent : Nat
  authority : Authority
  entry : CallerEntry base cpu message extent authority

def Invocation.scope {base : Val} (call : Invocation base) : BorrowScope :=
  callScope base call.cpu call.extent

def Invocation.granted {base : Val} (call : Invocation base) : Authority :=
  logicalAuthority base call.cpu call.message call.extent

def Invocation.env {base : Val} (call : Invocation base) :=
  Environment call.scope

structure Invocation.PubliclyAgrees {base : Val} (a b : Invocation base) : Prop where
  stack : a.cpu.regs.get .rsp = b.cpu.regs.get .rsp
  descriptor : a.cpu.regs.get .rdi = b.cpu.regs.get .rdi
  output : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi
  returnPC : a.cpu.mem.readSize .q (a.cpu.regs.get .rsp) = b.cpu.mem.readSize .q (b.cpu.regs.get .rsp)
  extent : a.extent = b.extent
  offset : a.message.offset = b.message.offset
  length : a.message.bytes.size = b.message.bytes.size

private theorem Invocation.scoped {base : Val} (call : Invocation base) : ScopedAuthority call.scope call.granted := by
  refine ⟨?_, fun _ h => h, fun _ h => .inl (.inl (.inr h))⟩
  intro p granted
  rcases granted with (header | payload | frame | image) | link
  · exact .inl (.inl (.inl (call.entry.memory.header_inside header)))
  · exact .inl (.inl (.inl (call.entry.memory.payload_inside payload)))
  · exact .inr (.inr frame)
  · exact .inl (.inl (.inr image))
  · exact .inl (.inr link)

private theorem Invocation.readOnly {base : Val} (call : Invocation base) (p : Val)
    (read : call.scope.shared p) : ¬call.granted.writable p := by
  intro write
  rcases read with (input | image) | link <;> rcases write with digest | frame
  · exact call.entry.memory.digestInput p ⟨digest, input⟩
  · exact call.entry.memory.frameInput p ⟨frame, input⟩
  · exact call.entry.memory.digestImage p ⟨digest, image⟩
  · exact call.entry.memory.frameImage p ⟨frame, image⟩
  · exact call.entry.linkDigest p ⟨link, digest⟩
  · exact call.entry.linkFrame p ⟨link, frame⟩

structure ABI (before out : Cpu) : Prop where
  stack : out.regs.get .rsp = before.regs.get .rsp + 8#64
  returnPC : out.rip = before.mem.readSize .q (before.regs.get .rsp)
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = before.regs.get (savedReg i)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : platformState out = platformState before

structure Result {base : Val} (call : Invocation base) (out : Cpu) : Prop where
  digest : ∀ i : Fin 64, out.mem.read (call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val) =
    (sha512 call.message).2[i.val].toBitVec
  abi : ABI call.cpu out
  shared : ∀ p, call.scope.shared p → out.mem.read p = call.cpu.mem.read p

private theorem caller_serial_result {base : Val} (call : Invocation base)
    {events} (path : LinkedReplay base call.granted call.cpu events (callerReturned call.cpu call.message)) :
    Result call (callerReturned call.cpu call.message) := by
  have result := callerReturn call.entry
  refine ⟨?_, ⟨result.stack, result.pc, result.saved, result.status, result.live, path.platform⟩, ?_⟩
  · intro i
    rw [result.memory]
    exact callerDigest_bytes call.entry i
  · intro p shared
    exact path.keepsReadOnly p (call.readOnly p shared)

private theorem liftNative {base : Val} (call : Invocation base) (env : call.env) {serial : Cpu}
    {events} (path : LinkedReplay base call.granted call.cpu events serial) (result : Result call serial) :
    ∃ out, LinkedSchedule base call.granted env 0 call.cpu events out ∧ Result call out := by
  obtain ⟨memory, run, cells⟩ := path.scheduled call.scoped (callerScope_code call.entry) env 0 call.cpu.mem
    (fun _ _ => rfl)
  refine ⟨_, run, ⟨?_, ?_, ?_⟩⟩
  · intro i
    let p := call.cpu.regs.get .rsi + BitVec.ofNat 64 i.val
    have within : (callMemory base call.cpu call.extent).digest.Contains p :=
      caller_region_contains_offset _ call.entry.memory.digestValid _ i.isLt
    exact (cells p (.inr (.inl within))).trans (result.digest i)
  · exact ⟨result.abi.stack, result.abi.returnPC, result.abi.saved, result.abi.status, result.abi.live, result.abi.platform⟩
  · intro p held
    exact (cells p (.inl held)).trans (result.shared p held)

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.env
  Profile := fun _ => Unit
  scope := Invocation.scope
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun call => 10008 * (messageBlocks call.message.bytes.data).length + 24770
  scheduled := fun {base} call env events out => LinkedSchedule base call.granted env 0 call.cpu events out
  costed := fun {base} call env _ events out cost =>
    LinkedSchedule base call.granted env 0 call.cpu events out ∧ cost = events.length
  samePublic := Invocation.PubliclyAgrees

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base call env
  obtain ⟨events, trace, _, count⟩ := callerReturned_trace call.entry call.entry rfl rfl rfl rfl rfl
  obtain ⟨out, run, result⟩ := liftNative call env trace (caller_serial_result call trace)
  exact ⟨out, events, run, count, result, fun e found access member =>
    (List.mem_singleton.mp member).symm ▸ trace.borrowed call.scoped e found⟩

set_option maxRecDepth 8192 in
private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨events, traceA, traceB, _⟩ := callerReturned_trace a.entry b.entry
    same.stack same.descriptor same.output same.offset same.length
  obtain ⟨outA, runA, _⟩ := liftNative a envA traceA (caller_serial_result a traceA)
  obtain ⟨outB, runB, _⟩ := liftNative b envB traceB (caller_serial_result b traceB)
  exact ⟨outA, outB, events, events.length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

namespace sha512

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements :=
  specification.equal complete timing (fun _ => ()) (fun h => h.1)

end sha512

end Crypto.SHA512OneShot.X86_64
