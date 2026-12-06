import Proofs.AES128GCMAE.ARMHashCompose
import Proofs.AES128GCMAE.ARMWriteback

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (runDecoded InstructionObservation caller_region_write caller_region_read)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlice_subset)
open Crypto.Reference (gcmRequired)

def tagRegion {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) (24 + call.plaintext.bytes.size) 16

def successWritten {base : Addr} (call : Invocation base) : Region :=
  regionSlice (outputBuffer call.cpu call.outputExtent) 8 (32 + call.plaintext.bytes.size)

theorem tag_address {base : Addr} (call : Invocation base) {s : State} {value : AES128GHASH.Block}
    (hash : HashPrefix call s value) : tagAddress s = (tagRegion call).base := by
  have count : entryCount call.cpu = BitVec.ofNat 64 call.plaintext.bytes.size := call.inputEncoding.count
  rw [tagAddress, hash.cursor, hash.work.count, count]
  simp only [tagRegion, ciphertextPayload, regionSlice, BitVec.ofNat_add, BitVec.add_assoc]

theorem success_written {base : Addr} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) : call.written = successWritten call := by
  unfold Invocation.written successWritten
  rw [if_neg (Nat.not_lt.mpr room)]
  rfl

private theorem output_word_write {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) (off width : Nat) (fits : off + width ≤ call.outputExtent) :
    s.mem.canWrite (call.cpu.readReg64 .x4 + BitVec.ofNat 64 off) width = true :=
  caller_region_write _ _ call.outputAccess.valid
    (fun p inside => write_of_run call run (call.outputAccess.writes p inside)) off width fits

private theorem workspace_word_read {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) (stack : s.sp = workspaceBase call.cpu)
    (off width : Nat) (fits : off + width ≤ 912) : s.mem.canRead (s.sp + BitVec.ofNat 64 off) width = true := by
  rw [stack]
  let r : Region := ⟨workspaceBase call.cpu + BitVec.ofNat 64 off, width⟩
  have read (p : Addr) (hit : r.Contains p) : s.mem.canRead p 1 = true :=
    read_of_run call run (call.stackAccess.bytes p (slot_inside call off width fits p hit))
  have grant := caller_region_read _ r (slot_valid call off width fits) read 0 width (by simp [r])
  simpa only [r, BitVec.add_zero] using grant

set_option maxRecDepth 10000 in
private theorem writeback_access {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) : WritebackAccess s := by
  have cap := call.capacity
  have length : 24 + call.plaintext.bytes.size + 16 ≤ call.outputExtent := by unfold gcmRequired at room; omega
  have tag := tag_address call hash
  refine ⟨workspace_word_read call run hash.stack 768 8 (by decide), workspace_word_read call run hash.stack 776 8 (by decide),
    workspace_word_read call run hash.stack 720 8 (by decide), workspace_word_read call run hash.stack 728 8 (by decide),
    ?_, ?_, ?_, ?_⟩
  · rw [tag]
    exact output_word_write call run (24 + call.plaintext.bytes.size) 8 (by omega)
  · rw [tag]
    change s.mem.canWrite (call.cpu.readReg64 .x4 + BitVec.ofNat 64 (24 + call.plaintext.bytes.size) + BitVec.ofNat 64 8) 8 = true
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact output_word_write call run (24 + call.plaintext.bytes.size + 8) 8 (by omega)
  · rw [hash.work.output]; exact output_word_write call run 8 8 (by omega)
  · rw [hash.work.output]; exact output_word_write call run 16 8 (by omega)

structure OutputWritten {base : Addr} (call : Invocation base) (before out : State) : Prop where
  memory : out.mem = wroteHeader before
  status : out.readReg64 .x0 = 0#64
  pc : out.pc = base + 0x16c#64
  running : out.status = .Running
  stack : out.sp = workspaceBase call.cpu

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2300000 in
theorem write_output {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (atOutput : s.pc = base + 0x138#64)
    (hash : HashPrefix call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (entryCapacity call.cpu).toNat) :
    let out := runDecoded writeResult s
    ∃ obs, LinkedExecution (imageAt base) s obs out ∧ OutputWritten call s out ∧ obs.length ≤ 13 ∧
      obs = writebackEvents (base + 0x138#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x4) (tagRegion call).base := by
  have access := writeback_access call start hash room
  obtain ⟨mem, result, pc, live, stack⟩ := writeback_effect s access
  have alive := live.trans hash.live
  have atLeave : (runDecoded writeResult s).pc = base + 0x16c#64 := by rw [pc, atOutput, BitVec.add_assoc]; rfl
  obtain ⟨events, core, path⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.2 atOutput (call.images.kept start) alive
  refine ⟨events, path, ⟨mem, result, atLeave, alive, stack.trans hash.stack⟩, ?_, ?_⟩
  · rw [core.event_count]; decide +kernel
  · rw [core.decoded_events, writeback_trace s access, atOutput, hash.stack, hash.work.output, tag_address call hash]

end Crypto.AES128GCMAE.ARM64
