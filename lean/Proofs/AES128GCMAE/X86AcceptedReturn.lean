import Proofs.AES128GCMAE.X86AcceptedBody
import Proofs.AES128GCMAE.X86SealedOutput

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase pushedMemory returnCode staticEvents)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations caller_return_public encrypt4_pushes_outside)
open Crypto.Reference (gcmRequired)

private theorem success_inside_output {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) {p : Val}
    (here : (successWritten call).Contains p) : (outputBuffer call.cpu call.outputExtent).Contains p := by
  apply Crypto.HMACSHA256.regionSlice_inside _ _ _ call.outputAccess.valid _ _ here
  change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent
  have := output_size call room
  omega

private theorem call_stack_outside_work {base : Val} (call : Invocation base) (p : Val)
    (away : ¬(callStack call.cpu).Contains p) : ¬(workingRegion call.cpu).Contains p :=
  fun h => away ((stack_slot call 0 1488 (by decide)).2 p h)

theorem success_written {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) : call.written = successWritten call := by
  unfold Invocation.written successWritten
  rw [if_neg (Nat.not_lt.mpr room)]

theorem keep_capacity {base : Val} (call : Invocation base) {s : Cpu} (auth : HashState call s (authenticationValue call))
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (bodyFrame : ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
      s.mem.read p = (pushedMemory call.cpu 6).read p) :
    (writeOutput s).readSize .q (call.cpu.regs.get .r8) = wrapperOutputCapacity call.cpu := by
  have fit := output_size call room
  unfold wrapperOutputCapacity
  apply Mem.readN_congr _ _ _ 8
  intro i hi
  let p := call.cpu.regs.get .r8 + BitVec.ofNat 64 i
  have header : (regionSlice (outputBuffer call.cpu call.outputExtent) 0 8).Contains p := by
    have h := caller_region_contains_offset _ (Crypto.HMACSHA256.regionSlice_valid _ 0 8 call.outputAccess.valid call.headers) i hi
    simpa only [regionSlice, outputBuffer, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using h
  have outside : ¬(successWritten call).Contains p := fun hit =>
    regionSlices_disjoint _ 0 8 8 (32 + call.plaintext.bytes.size) call.outputAccess.valid (by decide)
      (by change 8 + (32 + call.plaintext.bytes.size) ≤ call.outputExtent; omega) _ ⟨header, hit⟩
  have inside := caller_region_contains_offset _ call.outputAccess.valid i (by change i < call.outputExtent; have := call.headers; omega)
  have offStack : ¬(callStack call.cpu).Contains p := fun hit => call.stackOutput p ⟨hit, inside⟩
  exact (writeback_memory_frame call auth.work room p outside).trans
    ((bodyFrame p (call_stack_outside_work call p offStack) (fun hit => outside (ciphertext_inside_written call room p hit))).trans
      (encrypt4_pushes_outside _ _ (outside_saved call p offStack)))

private theorem saved_words_preserved {base : Val} (call : Invocation base) {s ready : Cpu} {events : List Event}
    (whole : LinkedReplay (family base) call.authority call.cpu events ready)
    (auth : HashState call s (authenticationValue call)) (written : ready.mem = writeOutput s)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat)
    (bodyFrame : ∀ p, ¬(workingRegion call.cpu).Contains p → ¬(ciphertextPayload call).Contains p →
      s.mem.read p = (pushedMemory call.cpu 6).read p) :
    ∀ (i : Fin 7) (j : Fin 8),
      let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
      ready.mem.read p = (pushedMemory call.cpu 6).read p := by
  intro i j
  let p := savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  by_cases saved : i.val < 6
  · have location : (regionSlice (callStack call.cpu) 1488 48).Contains p := by
      have term := caller_region_contains_offset _ (stack_slot call 1488 48 (by decide)).1 (8 * i.val + j.val)
        (by change 8 * i.val + j.val < 48; have := j.isLt; omega)
      simpa only [p, regionSlice, saved_address, BitVec.ofNat_add, BitVec.add_assoc] using term
    have inStack := (stack_slot call 1488 48 (by decide)).2 p location
    have offWork : ¬(workingRegion call.cpu).Contains p := fun hit =>
      regionSlices_disjoint _ 0 1488 1488 48 call.stackAccess.valid (by decide)
        (by change 1488 + 48 ≤ 1536; decide) p ⟨hit, location⟩
    have outside : ¬(successWritten call).Contains p := fun hit => call.stackOutput p ⟨inStack, success_inside_output call room hit⟩
    change ready.mem.read p = _
    rw [written]
    exact (writeback_memory_frame call auth.work room p outside).trans
      (bodyFrame p offWork (fun hit => outside (ciphertext_inside_written call room p hit)))
  · have last : i.val = 6 := by have := i.isLt; omega
    have position : p = call.cpu.regs.get .rsp + BitVec.ofNat 64 j.val := by
      dsimp [p]
      rw [last, show (BitVec.ofNat 64 (8 * 6)) = 48#64 from rfl]
      exact congrArg (· + BitVec.ofNat 64 j.val) (BitVec.sub_add_cancel _ _)
    have here : (returnSlot call.cpu).Contains p := by
      rw [position]
      exact caller_region_contains_offset _ call.returnAccess.valid j.val j.isLt
    have readonly : ¬call.authority.writable p := fun hit =>
      call.separate p (call.permissions.write p hit) (.inr (.inr (.inr (.inr (.inl here)))))
    have outside : 48 ≤ (p - savedBase call.cpu).toNat := by
      have delta : (p - savedBase call.cpu).toNat = 48 + j.val := by
        change (savedBase call.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val - savedBase call.cpu).toNat = _
        rw [last, BitVec.add_assoc, ← BitVec.ofNat_add, Crypto.ARM64.Imported.address_delta, BitVec.toNat_ofNat,
          Nat.mod_eq_of_lt (by have := j.isLt; omega : 8 * 6 + j.val < 2 ^ 64)]
      omega
    exact (whole.keeps_unwritable p readonly).trans (encrypt4_pushes_outside _ _ outside).symm

end Crypto.AES128GCMAE.X86_64

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.HMACSHA256.X86_64 (pushedMemory returnCode staticEvents)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.AES128CTR.X86_64 (observations observations_length caller_return_public encrypt4_pushes_outside)
open Crypto.Reference (gcmRequired gcmAE_accept ByteList gcmSeal)

structure AcceptedTrace {base : Val} (call : Invocation base) (events : List Event) : Prop where
  segments : ∃ (s ready : Cpu) (body : List Event), BodyTrace call s body ∧ ready.rip = wrapperPC base 0x202 ∧
    ready.regs.get .rsp = wrapperStack call.cpu ∧ ready.ms = none ∧
    events = (body ++ staticEvents (wrapperPC base 0x1c1) outputWrites
      (writebackAccesses (wrapperStack call.cpu) (call.cpu.regs.get .r8) (tagRegion call).base)) ++ observations (returnCode 824#64 7) ready

theorem AcceptedTrace.same_observations {base : Val} {a b : Invocation base} {left right : List Event}
    (same : SamePublic a b) (f : AcceptedTrace a left) (g : AcceptedTrace b right)
    (roomA : gcmRequired a.plaintext ≤ (wrapperOutputCapacity a.cpu).toNat)
    (roomB : gcmRequired b.plaintext ≤ (wrapperOutputCapacity b.cpu).toNat) : left = right := by
  obtain ⟨_, s, _, bodyA, pcA, stackA, liveA, eqA⟩ := f.segments
  obtain ⟨_, t, _, bodyB, pcB, stackB, liveB, eqB⟩ := g.segments
  have stack : s.regs.get .rsp = t.regs.get .rsp := stackA.trans ((common_workspace same).trans stackB.symm)
  have ret := caller_return_public 824#64 7 (pcA.trans pcB.symm) stack liveA liveB
  have ptr : (tagRegion a).base = (tagRegion b).base := by
    simp only [tagRegion, Crypto.HMACSHA256.regionSlice, outputBuffer, same.registers .r8 (by simp), same.inputCount]
  rw [eqA, eqB, bodyA.same_observations same bodyB roomA roomB, ret, ptr, common_workspace same, same.registers .r8 (by simp)]

def budget {base : Val} (call : Invocation base) : Nat := bodyBudget call + 19

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem accepted_native {base : Val} (call : Invocation base)
    (room : gcmRequired call.plaintext ≤ (wrapperOutputCapacity call.cpu).toNat) :
    ∃ out events, LinkedReplay (family base) call.authority call.cpu events out ∧
      Result call out ∧ events.length ≤ budget call ∧ AcceptedTrace call events := by
  obtain ⟨s, ev, body, auth, pc, trace, bodySize, frame⟩ := accepted_body call room
  let ready := execute outputWrites s
  obtain ⟨write, writes, endPC⟩ := replay_writeback call body pc auth.live auth.stack auth.work room
  have prefixPath := body.append write
  have sp : ready.regs.get .rsp = wrapperStack call.cpu := writes.stack.trans auth.stack
  have abi := wrapper_return_effect call.cpu ready writes.live sp call.link
    (saved_words_preserved call prefixPath auth writes.memory room frame)
  have back := wrapper_fragment checked_fragments.2.2.2.2.2.2.2.2.2.2 endPC
    ((call.images.kept call.imagesAllowed prefixPath) .wrapper) (call.imagesAllowed .wrapper)
    (return_grants call ready writes.live sp) abi.live
  have native := prefixPath.append back
  let out := wrapperReturn ready
  let sealed : ByteList := ⟨(wrapperOutputCapacity call.cpu).toNat, 24,
    gcmSeal call.key call.iv call.plaintext.bytes call.associated.bytes⟩
  obtain ⟨reference, wellFormed⟩ := gcmAE_accept call.key call.iv call.plaintext call.associated _ room
  have expected : call.reference = (0, some sealed) := reference
  have mem : out.mem = writeOutput s := abi.memory.trans writes.memory
  have serialized := encoded_output call auth room (keep_capacity call auth room frame)
  have rest : Result call out := by
    refine ⟨abi.link, abi.stack, abi.live, abi.registers, native.keeps_platform, ?_, ?_, ?_⟩
    · rw [abi.status, writes.status, expected]
    · intro value returned
      rw [expected] at returned
      have identity : sealed = value := Option.some.inj returned
      subst value
      rw [mem]
      exact ⟨wellFormed, call.capacity, serialized⟩
    · intro p held offStack offWritten
      have outside : ¬(successWritten call).Contains p := success_written call room ▸ offWritten
      have cipher : ¬(ciphertextPayload call).Contains p := fun hit => outside (ciphertext_inside_written call room p hit)
      rw [mem, writeback_memory_frame call auth.work room p outside,
        frame p (call_stack_outside_work call p offStack) cipher]
      exact encrypt4_pushes_outside _ _ (outside_saved call p offStack)
  refine ⟨out, _, native, rest, ?_, ⟨s, ready, ev, trace, endPC, sp, writes.live, rfl⟩⟩
  have writeCount : (staticEvents (wrapperPC base 0x1c1) outputWrites
      (writebackAccesses (wrapperStack call.cpu) (call.cpu.regs.get .r8) (tagRegion call).base)).length = 11 := by
    rw [static_length, writeback_code_bound]
    rfl
  have tailCount : (returnCode 824#64 7).length = 8 := by decide +kernel
  simp only [budget, List.length_append, writeCount, observations_length, tailCount]
  omega

end Crypto.AES128GCMAE.X86_64
