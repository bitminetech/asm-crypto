import Proofs.SHA512Blocks.X86OrdinaryNativeReplay
import Proofs.SHA512Blocks.X86OrdinaryDigestChain
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.SHA512Blocks.X86_64.Caller

open X86 Crypto.Baseline
open Crypto.Reference (ByteList)
open Crypto.Reference.SHA512Digest (messageBlocks)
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

theorem Invocation.scoped {base : Val} (call : Invocation base) : ScopedAuthority call.scope call.granted := by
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
    (Crypto.Reference.SHA512Digest.hash call.message.bytes.data)[i.val].toBitVec
  abi : ABI call.cpu out
  shared : ∀ p, call.scope.shared p → out.mem.read p = call.cpu.mem.read p

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinarySerialResult {base : Val} (call : Invocation base)
    {events} (path : LinkedReplay base call.granted call.cpu events (arbitraryDone call.cpu (ordinaryLength call.message))) :
    Result call (arbitraryDone call.cpu (ordinaryLength call.message)) := by
  have result := ordinaryWrapperReturn call.entry
  exact ⟨ordinaryReferenceBytes call.entry,
    ⟨result.stack, result.pc, ordinaryWrapperSaved call.entry, result.status, result.live, path.platform⟩,
    fun p held => path.keepsReadOnly p (call.readOnly p held)⟩

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinaryLiftNative {base : Val} (call : Invocation base) (env : call.env) {serial : Cpu}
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

set_option maxRecDepth 16384 in
set_option maxHeartbeats 2400000 in
theorem ordinaryScheduledResult {base : Val} (call : Invocation base) (env : call.env) :
    ∃ events out, LinkedSchedule base call.granted env 0 call.cpu events out ∧
      Result call out ∧ ∀ e ∈ events, CallAccess call.scope (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨events, path⟩ := ordinaryLinkedReplay call.entry
  obtain ⟨out, native, result⟩ := ordinaryLiftNative call env path (ordinarySerialResult call path)
  exact ⟨events, out, native, result, path.borrowed call.scoped⟩

end Crypto.SHA512Blocks.X86_64.Caller
