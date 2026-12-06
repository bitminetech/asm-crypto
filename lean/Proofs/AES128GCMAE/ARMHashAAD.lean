import Proofs.AES128GCMAE.ARMHashCall
import Proofs.AES128GCMAE.ARMBufferGeometry
import Proofs.AES128GCMAE.ARMWorkRegisters
import Proofs.AES128GCMAE.ARMHashSetupTiming

namespace Crypto.AES128GCMAE.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded)
open Crypto.HMACSHA256 (regionSlice stackRegion)
open AES128GHASH.ARM64 (inputRegion count)

structure AadReady {base : Addr} (call : Invocation base) (before out : State) : Prop where
  window : HashWindow call out
  pc : out.pc = base + 0xec#64
  work : WorkRegisters call.cpu out
  memory : out.mem = before.mem
  pointer : out.readReg64 .x2 = (aadPayload call).base
  length : (count out).toNat = call.associated.bytes.size
  bytes : ∀ i (inside : i < call.associated.bytes.size),
    out.mem.read8 ((aadPayload call).base + BitVec.ofNat 64 i) = call.associated.bytes[i].toBitVec

private theorem aad_count_fits {base : Addr} (call : Invocation base) : call.associated.bytes.size < 2 ^ 64 := by
  have bound : (call.cpu.readReg64 .x3).toNat + call.aadExtent ≤ 2 ^ 64 := call.aadAccess.valid
  obtain ⟨header, _, offset, payload⟩ := call.aadLayout
  have := call.aadSize
  omega

set_option maxRecDepth 11000 in
set_option maxHeartbeats 3100000 in
theorem place_associated {base : Addr} (call : Invocation base) {s : State} {prior : List InstructionObservation}
    (start : LinkedExecution (imageAt base) call.cpu prior s) (pc : s.pc = base + 0xd0#64)
    (active : s.status = .Running) (stack : s.sp = workspaceBase call.cpu) (args : WorkRegisters call.cpu s) :
    ∃ obs, LinkedExecution (imageAt base) s obs (runDecoded setAssociated s) ∧ AadReady call s (runDecoded setAssociated s) ∧
      obs.length ≤ 7 ∧ obs = aadSetupEvents (base + 0xd0#64) (workspaceBase call.cpu) (call.cpu.readReg64 .x3) := by
  let out := runDecoded setAssociated s
  have offsetRead : s.mem.canRead (associatedHeader s) 8 = true := by
    rw [associatedHeader, args.associated]
    exact aad_word_read call start 8 (by decide)
  have countRead : s.mem.canRead (s.readReg64 .x22 + 16#64) 8 = true := by
    rw [args.associated]
    exact aad_word_read call start 16 (by decide)
  obtain ⟨y, h, source, length, sameStack, mem, status, cursor⟩ := associated_arguments s offsetRead countRead
  have atHash : out.pc = base + 0xec#64 := by rw [cursor, pc, BitVec.add_assoc]; rfl
  have alive : out.status = .Running := status.trans active
  obtain ⟨events, core, native⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.1 pc (call.images.kept start) alive
  have history := start.append native
  have aad := aad_encoding_kept call start
  have pointer : out.readReg64 .x2 = (aadPayload call).base := by
    rw [source, associatedAddr, associatedHeader, args.associated, aad.offset]
    rfl
  have byteCount : (count out).toNat = call.associated.bytes.size := by
    change (out.readReg64 .x3).toNat = _
    rw [length, args.associated, aad.count, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (aad_count_fits call)]
  have sourceRegion : inputRegion out = aadPayload call := by unfold inputRegion; rw [pointer, byteCount]; rfl
  have access : Readable out.mem (inputRegion out) := by
    rw [sourceRegion]
    exact ⟨aad_payload_valid call, fun p hit => read_of_run call history (call.aadAccess.bytes p (aad_payload_inside call p hit))⟩
  have regionDisjoint : (stackRegion (workspaceBase call.cpu) 16).Disjoint (inputRegion out) := by
    rw [sourceRegion]
    intro p hit
    exact call.separate p (.inl (child_inside call 16 (by decide) p hit.1))
      (.inr (.inr (.inr (.inl (aad_payload_inside call p hit.2)))))
  refine ⟨events, native, ⟨⟨⟨.associated, atHash⟩, alive, sameStack.trans stack,
    y.trans (congrArg (· + 768#64) stack), h.trans (congrArg (· + 704#64) stack), access, regionDisjoint⟩,
    atHash, associated_keeps_args args, mem, pointer, byteCount, ?_⟩, ?_, ?_⟩
  · intro i fits
    rw [mem]
    simp only [aadPayload, aadBuffer, regionSlice, BitVec.add_assoc, ← BitVec.ofNat_add]
    simpa only [getElem!_pos call.associated.bytes i fits] using aad.bytes ⟨i, fits⟩
  · rw [core.event_count]; decide +kernel
  · rw [core.decoded_events, aad_setup_trace s offsetRead countRead, pc, stack, args.associated]

end Crypto.AES128GCMAE.ARM64
