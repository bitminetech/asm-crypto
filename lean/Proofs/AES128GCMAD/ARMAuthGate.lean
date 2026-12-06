import Proofs.AES128GCMAD.ARMTagCompose

namespace Crypto.AES128GCMAD.ARM64

open Arm64 Crypto.Baseline
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.ARM64.Imported (InstructionObservation runDecoded caller_region_read)
open Crypto.HMACSHA256 (EncodedByteList regionSlice)
open Crypto.HMACSHA256.ARM64 (frameMem)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.AES128GCMAE.ARM64 (Addr entryCapacity workspaceBase workingStack inputBuffer wrapperRegisters)
open Crypto.Reference (gcmTagMatches aes128Expand)

def tagAccepted {base : Addr} (call : Invocation base) : Prop :=
  gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes

instance {base : Addr} (call : Invocation base) : Decidable (tagAccepted call) :=
  inferInstanceAs (Decidable (gcmTagMatches (aes128Expand call.key) call.iv call.sealed.bytes call.associated.bytes))

private theorem workspace_read {base : Addr} (call : Invocation base) {s : State} {events : List InstructionObservation}
    (run : LinkedExecution (imageAt base) call.cpu events s) (sp : s.sp = workspaceBase call.cpu)
    (off width : Nat) (fits : off + width ≤ 912) : s.mem.canRead (s.sp + BitVec.ofNat 64 off) width = true := by
  rw [sp]
  let region : Region := ⟨workspaceBase call.cpu + BitVec.ofNat 64 off, width⟩
  have read (p : Addr) (hit : region.Contains p) : s.mem.canRead p 1 = true :=
    read_of_run run (call.stackAccess.bytes p (slot_inside call off width fits p hit))
  have grant := caller_region_read s.mem region (slot_valid call off width fits) read 0 width (by simp [region])
  simpa only [region, BitVec.add_zero] using grant

def tagVisit {base : Addr} (call : Invocation base) : List InstructionObservation :=
  combineTagEvents (base + 0x128#64) (workspaceBase call.cpu) ++
    tagTestEvents (base + 0x140#64) (workspaceBase call.cpu) (suppliedAddress (inputBuffer call.cpu call.sealedExtent).base call.sealed)
      (base + (if tagAccepted call then 0x15c#64 else 0x188#64))

structure AuthenticationTrace {base : Addr} (call : Invocation base) (events : List InstructionObservation) : Prop where
  body : ∃ observed, AuthenticatedBodyTrace call observed ∧ events = observed ++ tagVisit call

structure AuthGate {base : Addr} (call : Invocation base) (out : State) : Prop where
  pc : out.pc = base + (if tagAccepted call then 0x15c#64 else 0x188#64)
  running : out.status = .Running
  status : out.readReg64 .x0 = 3#64
  stack : out.sp = workspaceBase call.cpu
  work : WorkArguments call out
  cursor : out.readReg64 .x25 = (ciphertextPayload call).base
  decipher : DecipherMaterial call out
  localFrame : ∀ p, ¬(workingStack call.cpu).Contains p → out.mem.cells p = (frameMem call.cpu 96#64).cells p

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4500000 in
theorem authenticate_gate {base : Addr} (call : Invocation base) (hasTag : 16 ≤ call.sealed.bytes.size)
    (room : 24 + (call.sealed.bytes.size - 16) ≤ (entryCapacity call.cpu).toNat) :
    ∃ events out, LinkedExecution (imageAt base) call.cpu events out ∧ AuthGate call out ∧ AuthenticationTrace call events := by
  obtain ⟨bodyEvents, s, body, pc, auth, bodyTrace⟩ := authenticated_state call hasTag room
  let material := runDecoded combineTag s
  let out := runDecoded (tagDifference ++ [tagBranch]) material
  have grants : TagMaterial s := ⟨workspace_read call body auth.stack 768 8 (by decide),
    workspace_read call body auth.stack 776 8 (by decide), workspace_read call body auth.stack 720 8 (by decide),
    workspace_read call body auth.stack 728 8 (by decide)⟩
  obtain ⟨_, _, mem, next, live, stack⟩ := combine_tag_effect s grants
  have atGate : material.pc = base + 0x140#64 := by rw [next, pc, BitVec.add_assoc]; rfl
  have active : material.status = .Running := live.trans auth.live
  obtain ⟨combineEvents, combineReplay, combined⟩ := wrapper_fragment fragment_layout.2.2.2.2.2.2.2.2.1 pc (call.images.kept body) active
  have history := body.append combined
  have expected := combine_tag_reference call auth grants
  have work : WorkArguments call material := auth.work.frame (decoded_register_frame _ _ _ (by decide +kernel))
  have cursor : material.readReg64 .x25 = (ciphertextPayload call).base :=
    ((decoded_register_frame (fun i => i == 25) combineTag s (by decide +kernel)).regs 25#5 (by decide)).trans auth.cursor
  have payloadWord : material.readReg64 .x24 = BitVec.ofNat 64 (call.sealed.bytes.size - 16) := by
    simpa using congrArg (BitVec.ofNat 64) work.count
  have tagAt : tagAddress material = suppliedAddress (inputBuffer call.cpu call.sealedExtent).base call.sealed := by
    rw [tagAddress, cursor, payloadWord, ciphertextPayload, regionSlice, suppliedAddress, BitVec.ofNat_add, BitVec.add_assoc]
  have encoded : EncodedByteList material.mem (inputBuffer call.cpu call.sealedExtent).base call.sealed := by
    apply call.sealedEncoding.preserved call.sealedLayout call.sealedSize call.sealedAccess.valid
    intro p inside
    have noStack := fun hit => call.separate p (.inl hit) (.inr (.inr (.inl inside)))
    change material.mem = s.mem at mem
    rw [mem]
    exact auth.frame p noStack
  have fits : call.sealed.offset + (call.sealed.bytes.size - 16) + 16 ≤ call.sealedExtent := by
    have := call.sealedLayout.2.2.1
    have := call.sealedLayout.2.2.2
    have := call.sealedSize
    omega
  have readable (p : Addr) (hit : (inputBuffer call.cpu call.sealedExtent).Contains p) : material.mem.canRead p 1 = true :=
    read_of_run history (call.sealedAccess.bytes p hit)
  have lo : material.mem.canRead (tagAddress material) 8 = true := by
    rw [tagAt, suppliedAddress]
    exact caller_region_read material.mem _ call.sealedAccess.valid readable _ _
      (by change call.sealed.offset + (call.sealed.bytes.size - 16) + 8 ≤ call.sealedExtent; omega)
  have hi : material.mem.canRead (tagAddress material + 8#64) 8 = true := by
    rw [tagAt, suppliedAddress, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_read material.mem _ call.sealedAccess.valid readable _ _
      (by change call.sealed.offset + (call.sealed.bytes.size - 16) + 8 + 8 ≤ call.sealedExtent; omega)
  obtain ⟨testEvents, compared, destination, status, gateMemory, gateStack, gateLive, tested⟩ :=
    tag_gate_reference call material (call.images.kept history) active atGate _ encoded hasTag tagAt lo hi expected
  have outputWork : WorkArguments call out := work.frame (decoded_register_frame _ _ _ (by decide +kernel))
  have outputCursor : out.readReg64 .x25 = (ciphertextPayload call).base :=
    ((decoded_register_frame (fun i => i == 25) (tagDifference ++ [tagBranch]) material (by decide +kernel)).regs 25#5 (by decide)).trans cursor
  refine ⟨_, out, history.append compared, ⟨destination, gateLive, status, gateStack.trans (stack.trans auth.stack),
    outputWork, outputCursor, auth.decipher.keep (fun p _ =>
      congrArg (fun m : Arm64.Memory => m.cells p) (gateMemory.trans mem)), ?_⟩, ?_⟩
  · intro p outside
    exact (congrArg (fun m : Arm64.Memory => m.cells p) (gateMemory.trans mem)).trans (auth.localFrame p outside)
  · have materialStack : material.sp = workspaceBase call.cpu := stack.trans auth.stack
    refine ⟨bodyEvents, bodyTrace, ?_⟩
    change (bodyEvents ++ combineEvents) ++ testEvents = _
    rw [combineReplay.decoded_events, combine_tag_trace s grants, pc, auth.stack, tested, atGate, materialStack, tagAt, destination]
    simp only [tagVisit, tagAccepted, List.append_assoc]

end Crypto.AES128GCMAD.ARM64
