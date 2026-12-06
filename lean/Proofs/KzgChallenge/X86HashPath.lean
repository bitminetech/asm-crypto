import Proofs.KzgChallenge.X86CallEdge
import Proofs.KzgChallenge.X86HashEntry

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.X86_64

open Crypto.HMACSHA256.X86_64 (rangeEvents)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.X86_64 (Event NativeSerial ImageLoaded byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (EncodedByteList regionSlice_valid regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (copyEvents copySteps entered_frame_stack store64_outside)
open Crypto.Kzg.FrFromDigest (digestAt)

attribute [local irreducible] copySteps copyEvents

private theorem copy_length (pc src dst : Val) (count : Nat) :
    (Crypto.HMACSHA256.X86_64.copyEvents pc src dst count).length = count + 1 := by
  simp [Crypto.HMACSHA256.X86_64.copyEvents]

def observedCopy (site : CopySite) (s : Cpu) : List Event :=
  copyEvents s.rip (s.regs.get .rsi) (s.regs.get .rdi) site.count

structure WorkspacePath {image : Image} {base : Val} (c : Invocation image base)
    (body : List Event) (ready : Cpu) : Prop where
  run : LinkedReplay (family image base) c.authority c.cpu body ready
  length : body.length = 131148
  shape : ∃ b, CopyResult .blob (blobStart c.cpu) b ∧
    body = ((preludeEvents c.cpu ++ observedCopy .blob (blobStart c.cpu)) ++
      rangeEvents commitmentArguments b) ++ observedCopy .commitment (readyCommitment b)
  encoding : EncodedByteList (byteView ready.mem) (c.cpu.regs.get .rcx) (message c.blob c.commitment)
  pc : ready.rip = base + 118#64
  stack : ready.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  output : ready.regs.get .rbx = c.cpu.regs.get .rdi
  scratch : ready.regs.get .r13 = c.cpu.regs.get .rcx
  live : ready.ms = none
  frame : ∀ p, ¬(workRegion c.cpu).Contains p → ready.mem.read p = (framed c.cpu).mem.read p

private theorem copied_register {s mid out : Cpu}
    (first : CopyResult .blob (blobStart s) mid)
    (second : CopyResult .commitment (readyCommitment mid) out)
    (r : GPR) (notSource : r ≠ .rsi) (notDest : r ≠ .rdi) (notCount : r ≠ .rcx) :
    out.regs.get r = (blobStart s).regs.get r := by
  rw [second.other _ notSource notDest notCount]
  simp only [readyCommitment]
  rw [Regs.get_set_ne _ _ _ _ (Ne.symm notCount), Regs.get_set_ne _ _ _ _ (Ne.symm notSource)]
  exact first.other _ notSource notDest notCount

set_option maxHeartbeats 6000000 in
theorem runs_workspace {image : Image} {base : Val} (c : Invocation image base) :
    ∃ head ready, WorkspacePath c head ready := by
  have text := c.wrapper_authority
  obtain ⟨initial, head, prefixCount, prefixTrace⟩ := wrapper_enters_blob c
  let b := copySteps (blobStart c.cpu) (CopySite.blob.count + 1)
  obtain ⟨copies, blob⟩ := fetched_blob c (head.keeps_code text c.loaded)
  have toBlob := head.append copies
  have pc : b.rip = base + 108#64 := by
    rw [blob.next, (blob_cursor c.cpu).2.2.2, c.pc, BitVec.add_assoc]
    rfl
  have decoded := checked_fragment image Fragment.commitment
  rw [commitment_arguments_decoded] at decoded
  obtain ⟨mid, move, midCount, moveTrace⟩ := replay_sequence decoded pc text
    (toBlob.keeps_code text c.loaded) (commitment_arguments_ready c b pc blob.live)
  rw [commitment_argument_effect _ blob.live] at move
  have pre := toBlob.append move
  obtain ⟨copyCommit, done⟩ := fetched_commitment c blob (pre.keeps_code text c.loaded)
  have result := pre.append copyCommit
  have atTail : (copySteps (readyCommitment b) (CopySite.commitment.count + 1)).rip = base + 118#64 := by
    have advance := done.next
    rw [advance]
    change b.rip + 8#64 + 2#64 = _
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    rfl
  have stack := copied_register blob done .rsp (by decide) (by decide) (by decide)
  have stackAtEntry := blob_stack c.cpu
  have saved := saved_args_at_blob c.cpu
  refine ⟨_, _, result, ?_, ?_, workspace_encoded c blob done, atTail, stack.trans stackAtEntry,
    (copied_register blob done .rbx (by decide) (by decide) (by decide)).trans ?_,
    (copied_register blob done .r13 (by decide) (by decide) (by decide)).trans ?_, done.live,
    copied_workspace_frame c blob done⟩
  · simp only [List.length_append, copy_length, prefixCount, midCount, commitmentArguments, List.length_cons, List.length_nil]
    rfl
  · exact ⟨b, blob, by simp only [prefixTrace, moveTrace, observedCopy]; rfl⟩
  · exact saved.1
  · exact saved.2.2

def nestedStack (s : Cpu) : Region := ⟨s.regs.get .rsp - 568#64, 512⟩

structure HashPath {image : Image} {base : Val} (c : Invocation image base)
    (wrapper hash : List Event) (ready inner out : Cpu) : Prop where
  workspacePath : ∃ head, WorkspacePath c head ready
  entry : LinkedReplay (family image base) c.authority c.cpu wrapper inner
  shape : ∃ head, WorkspacePath c head ready ∧
    wrapper = (head ++ rangeEvents (calleeArguments .r13) ready) ++
      callEvents image true (X86.run (calleeArguments .r13) ready)
  returnSlot : inner.mem.readSize .q (inner.regs.get .rsp) = base + 133#64
  abi : HashABI c.cpu inner
  hashRun : NativeSerial (callTarget image base true) inner out (message c.blob c.commitment) 131200 c.authority hash
  digest : digestAt (byteView out.mem) (c.cpu.regs.get .rcx + 131200#64) =
    (Crypto.Reference.sha256 (message c.blob c.commitment)).2
  returns : out.rip = base + 133#64
  output : out.regs.get .rbx = c.cpu.regs.get .rdi
  scratch : out.regs.get .r13 = c.cpu.regs.get .rcx
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64
  live : out.ms = none
  frame : ∀ p, ¬(workRegion c.cpu).Contains p → ¬(nestedStack c.cpu).Contains p →
    out.mem.read p = (framed c.cpu).mem.read p

private theorem hash_loaded {image : Image} {base : Val} (c : Invocation image base) {s : Cpu}
    {events : List Event} (path : LinkedReplay (family image base) c.authority c.cpu events s) :
    ImageLoaded (callTarget image base true) s.mem := by
  intro i valid
  let h := hashRegion image base
  have mem : h ∈ sharedRegions image base c.cpu := by simp [h, sharedRegions]
  have size := c.valid h (List.mem_append_left _ mem)
  have seen := caller_region_contains_offset h size i valid
  have exec := c.execute h (by simp [h]) _ seen
  have readonly := c.executableReadonly _ exec
  have noWrite := path.keeps_unwritable _ readonly
  exact noWrite.trans (c.hashLoaded i valid)

private theorem encoded_push {image : Image} {base : Val} (c : Invocation image base) {s args : Cpu}
    (run : EncodedByteList (byteView s.mem) (c.cpu.regs.get .rcx) (message c.blob c.commitment))
    (memory : args.mem = s.mem) (sp : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64) :
    EncodedByteList (byteView (called image base true args).mem) (c.cpu.regs.get .rcx)
      (message c.blob c.commitment) := by
  have stackIn : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have workIn : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid _ (List.mem_append_right _ stackIn)
  have work := c.valid _ (List.mem_append_right _ workIn)
  have ptr : args.regs.get .rsp - 8#64 = (ownedStack c.cpu).base + BitVec.ofNat 64 504 := by
    change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [sp]
    bv_omega
  have unchanged (p : Val) (here : (workRegion c.cpu).Contains p) :
      (byteView (called image base true args).mem).read8 p = (byteView s.mem).read8 p := by
    rw [Crypto.X86_64.byteView_read, Crypto.X86_64.byteView_read, (call_registers image base true args).2.2.1, memory]
    apply store64_outside
    rw [ptr, Crypto.HMACSHA256.copy_offset_distance _ _ _ (by
      have a := caller_outside_delta (ownedStack c.cpu) valid p (fun h => c.stackWork p ⟨h, here⟩)
      change 568 ≤ (p - (ownedStack c.cpu).base).toNat at a
      omega)]
    have a := caller_outside_delta (ownedStack c.cpu) valid p (fun h => c.stackWork p ⟨h, here⟩)
    change 568 ≤ (p - (ownedStack c.cpu).base).toNat at a
    omega
  have read (off : Nat) (fits : off + 8 ≤ 131232) :
      (byteView (called image base true args).mem).read64 (c.cpu.regs.get .rcx + BitVec.ofNat 64 off) =
        (byteView s.mem).read64 (c.cpu.regs.get .rcx + BitVec.ofNat 64 off) := by
    rw [← Crypto.X86_64.byteView_read64, ← Crypto.X86_64.byteView_read64]
    apply word_frame
    intro j hj
    rw [← Crypto.X86_64.byteView_read, ← Crypto.X86_64.byteView_read, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact unchanged _ (caller_region_contains_offset (workRegion c.cpu) work _ (by change _ < 131232; omega))
  refine ⟨?_, ?_, ?_, ?_⟩
  · have zero := read 0 (by decide)
    simp only [BitVec.add_zero] at zero
    exact zero.trans run.size
  · exact (read 8 (by decide)).trans run.offset
  · exact (read 16 (by decide)).trans run.count
  · intro i
    have bound := message_size c.blob c.commitment
    have iLt : i.val < 131152 := bound ▸ i.isLt
    change (byteView (called image base true args).mem).read8
      (c.cpu.regs.get .rcx + BitVec.ofNat 64 (24 + i.val)) = _
    exact (unchanged _ (caller_region_contains_offset (workRegion c.cpu) work _ (by change _ < 131232; omega))).trans
      (run.bytes i)

private theorem hash_frame {image : Image} {base : Val} (c : Invocation image base)
    {ready args inner out : Cpu} {head hash : List Event}
    (w : WorkspacePath c head ready)
    (abi : HashABI c.cpu inner)
    (fromCall : inner = called image base true args)
    (saves : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64)
    (mem : args.mem = ready.mem)
    (h : NativeSerial (callTarget image base true) inner out (message c.blob c.commitment) 131200 c.authority hash) :
    ∀ p, ¬(workRegion c.cpu).Contains p → ¬(nestedStack c.cpu).Contains p →
      out.mem.read p = (framed c.cpu).mem.read p := by
  intro p noWork noStack
  have workMember : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have wide := c.valid _ (List.mem_append_right _ f)
  have work := c.valid _ (List.mem_append_right _ workMember)
  have stack : Crypto.X86_64.stackRegion inner = nestedStack c.cpu := by
    change (⟨inner.regs.get .rsp - 504#64, 512⟩ : Region) = _
    rw [abi.stack, BitVec.sub_sub]
    rfl
  have dest : Crypto.X86_64.outputRegion inner = hashOutput (c.cpu.regs.get .rcx) :=
    congrArg (fun p : Val => (⟨p, 32⟩ : Region)) abi.output
  have outsideOutput : ¬(Crypto.X86_64.outputRegion inner).Contains p := by
    rw [dest]
    exact fun hit => noWork (Crypto.HMACSHA256.regionSlice_inside _ _ _ work (by change _ ≤ 131232; decide) p hit)
  have outsideStack : ¬(Crypto.X86_64.stackRegion inner).Contains p := by rw [stack]; exact noStack
  have hashFrame := h.result.frame p outsideOutput outsideStack
  rw [hashFrame, fromCall, (call_registers image base true args).2.2.1, mem]
  have nested : nestedStack c.cpu = Crypto.HMACSHA256.regionSlice (ownedStack c.cpu) 0 512 := by
    unfold nestedStack Crypto.HMACSHA256.regionSlice
    simp [ownedStack]
  have valid := Crypto.HMACSHA256.regionSlice_valid (ownedStack c.cpu) 0 512 wide (by change _ ≤ 568; decide)
  have delta := caller_outside_delta (nestedStack c.cpu) (nested ▸ valid) p noStack
  change 512 ≤ (p - (ownedStack c.cpu).base).toNat at delta
  have localSlot : args.regs.get .rsp - 8#64 = (ownedStack c.cpu).base + BitVec.ofNat 64 504 := by
    change args.regs.get .rsp - 8#64 = c.cpu.regs.get .rsp - 568#64 + BitVec.ofNat 64 504
    rw [saves]
    bv_omega
  rw [store64_outside]
  · exact w.frame p noWork
  · rw [localSlot, Crypto.HMACSHA256.copy_offset_distance _ _ _ (by omega)]
    omega

set_option maxHeartbeats 6000000 in
theorem runs_hash {image : Image} {base : Val} (c : Invocation image base) :
    ∃ wrapper hash ready inner out, HashPath c wrapper hash ready inner out := by
  obtain ⟨head, ready, w⟩ := runs_workspace c
  have decoded := checked_fragment image Fragment.hashArgs
  rw [sha_arguments_decoded] at decoded
  let text := c.wrapper_authority
  obtain ⟨arguments, prepared, _, argTrace⟩ := replay_sequence decoded w.pc text
    (w.run.keeps_code text c.loaded) (callee_arguments_ready c ready true w.pc w.live)
  let args := X86.run (calleeArguments .r13) ready
  have effect := callee_argument_effect ready .r13 w.live
  have atCall : args.rip = base + BitVec.ofNat 64 (callOffset true) := by
    change (X86.run (calleeArguments .r13) ready).rip = _
    rw [effect]
    change ready.rip + 10#64 = _
    rw [w.pc, BitVec.add_assoc]
    rfl
  have spBefore : args.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    change (X86.run (calleeArguments .r13) ready).regs.get .rsp = _
    rw [effect]
    simpa (config := {decide := true}) [Regs.get_set_ne] using w.stack
  have still : args.ms = none := by change (X86.run _ ready).ms = _; rw [effect]; exact w.live
  have memory : args.mem = ready.mem := by change (X86.run _ ready).mem = _; rw [effect]
  have pre := w.run.append prepared
  have edge := edge_path c true args atCall spBefore still (pre.keeps_code text c.loaded)
  have linked := pre.append edge
  let inner := called image base true args
  have regs := call_registers image base true args
  have abi : HashABI c.cpu inner := by
    refine ⟨?_, ?_, ?_⟩
    · rw [regs.2.1 .rdi (by decide)]
      change (X86.run _ ready).regs.get .rdi = _
      rw [effect]
      simpa (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same] using w.scratch
    · rw [regs.2.1 .rsi (by decide)]
      change (X86.run _ ready).regs.get .rsi = _
      rw [effect]
      simp [w.scratch]
    · rw [regs.1, spBefore, BitVec.sub_sub]
      rfl
  have returned : inner.mem.readSize .q (inner.regs.get .rsp) = base + 133#64 := by
    rw [return_slot, atCall, BitVec.add_assoc]
    rfl
  have canonicalReturn : canonical (inner.mem.readSize .q (inner.regs.get .rsp)) = true := by
    rw [returned]
    exact (text.code 133 (by cases image <;> decide +kernel)).1
  have encoding := encoded_push c w.encoding memory spBefore
  have grants := hash_resources c inner abi (hash_loaded c linked)
  obtain ⟨out, hash, h, digest⟩ := execute_hash c.blob c.commitment regs.2.2.2.1
    (regs.2.2.2.2.trans still) (abi.input.symm ▸ encoding) grants canonicalReturn
  rw [abi.output] at digest
  have dest : inner.regs.get .rbx = c.cpu.regs.get .rdi := by
    rw [regs.2.1 .rbx (by decide)]
    change (X86.run _ ready).regs.get .rbx = _
    rw [effect]
    simpa (config := {decide := true}) [Regs.get_set_ne] using w.output
  have work : inner.regs.get .r13 = c.cpu.regs.get .rcx := by
    rw [regs.2.1 .r13 (by decide)]
    change (X86.run _ ready).regs.get .r13 = _
    rw [effect]
    simpa (config := {decide := true}) [Regs.get_set_ne] using w.scratch
  have stack : out.regs.get .rsp = c.cpu.regs.get .rsp - 56#64 := by
    rw [h.result.stack, abi.stack]
    bv_omega
  exact ⟨_, hash, ready, inner, out, ⟨head, w⟩, linked, ⟨head, w, by rw [argTrace]⟩, returned, abi, h, digest, h.result.pc.trans returned,
    (h.result.saved 0).trans dest, (h.result.saved 3).trans work, stack, h.result.live,
    hash_frame c w abi rfl spBefore memory h⟩

end Crypto.Kzg.Challenge.X86_64
