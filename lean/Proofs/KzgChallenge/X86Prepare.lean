import Proofs.KzgChallenge.X86HeaderReady

set_option autoImplicit false
set_option maxRecDepth 8192

namespace Crypto.Kzg.Challenge.X86_64

open Crypto.HMACSHA256.X86_64 (rangeEvents)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (copy_offset_distance)
open Crypto.HMACSHA256.X86_64 (saveCode entered_frame_pc entered_frame_live entered_frame_register store64_outside)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)

theorem fork_domain_from_initial {image : Image} {base : Val} (c : Invocation image base) :
    let s := annotated c.cpu
    s.mem.readSize .q (domainBase base) = domainLowWord ∧
    (s.mem.writeSize .q (s.regs.get .r13 + 24#64) domainLowWord).readSize .q (domainBase base + 8#64) =
      domainHighWord := by
  let d := domainRegion base
  have dm : d ∈ sharedRegions image base c.cpu := by simp [d, sharedRegions]
  have w : workRegion c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have f : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have valid := c.valid d (List.mem_append_left _ dm)
  have workValid := c.valid _ (List.mem_append_right _ w)
  have preserved (p : Val) (h : d.Contains p) : (annotated c.cpu).mem.read p = c.cpu.mem.read p :=
    annotated_frame c p (fun hit => c.borrow _ f _ dm p ⟨hit, h⟩)
      (fun hit => c.borrow _ w _ dm p ⟨hit, h⟩)
  have under (i : Nat) (h : i < 16) : d.Contains (domainBase base + BitVec.ofNat 64 i) :=
    caller_region_contains_offset d valid i h
  refine ⟨?_, ?_⟩
  · refine (word_frame _ _ _ (fun i h => preserved _ (under i (by omega)))).trans c.domainLow
  · refine (word_frame _ _ _ ?_).trans c.domainHigh
    intro i hi
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 8 = 8#64 from rfl, ← BitVec.ofNat_add]
    have inDomain := under (8 + i) (by omega)
    have away := caller_outside_delta (workRegion c.cpu) workValid _
      (fun hit => c.borrow _ w _ dm _ ⟨hit, inDomain⟩)
    change 131232 ≤ (domainBase base + BitVec.ofNat 64 (8 + i) - scratchData c.cpu).toNat at away
    have offset := (annotated_regs c.cpu).2.2.2
    rw [offset, store64_outside]
    · exact preserved _ inDomain
    · rw [← show BitVec.ofNat 64 24 = 24#64 from rfl, copy_offset_distance _ _ _ (by omega)]
      omega

theorem save_effect (image : Image) (s : Cpu) (live : s.ms = none) :
    X86.run (saveCode .key) s = framed s := by
  have same := save_run image s live
  change (Crypto.HMACSHA256.X86_64.runRange (routine image.linked) 0 7 s) = some (framed s) at same
  rw [Crypto.HMACSHA256.X86_64.runRange, save_decoded, Option.map_some] at same
  exact Option.some.inj same

theorem chunk_span (image : Image) : Crypto.Keccak256.byteLength (chunks image) = 184 := by
  cases image <;> decide +kernel

theorem capacity_ready {image : Image} {base : Val} {a : Authority} (s : Cpu)
    (text : Crypto.X86_64.Linked.CodeAuthority (chunks image) base a)
    (pc : (framed s).rip = base + 14#64) (live : (framed s).ms = none)
    (read : ∀ p, Crypto.X86_64.DataByte ⟨false, s.regs.get .rdx, 8⟩ p →
      canonical p = true ∧ a.readable p) :
    Ready a (framed s) Qualified.guardCode := by
  have arg : (framed s).regs.get .rdx = s.regs.get .rdx :=
    entered_frame_register .key s .rdx (by decide)
  unfold Qualified.guardCode
  refine ⟨live, ⟨[⟨false, s.regs.get .rdx, 8⟩], ?_, one_access
    (text_byte text (off := 14) pc (by rw [chunk_span]; decide)) ?_⟩, ?_⟩
  · simp [Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
      Crypto.X86_64.operandAccess, Size.bytes, Ea.addr, Ea.offset, arg]
  · exact read
  rw [Qualified.compare _ live]
  refine ⟨live, ⟨[], rfl, text_byte text (off := 21) ?_ (by rw [chunk_span]; decide), by simp⟩, trivial⟩
  change (framed s).rip + 7#64 = _
  rw [pc, BitVec.add_assoc]
  rfl

private theorem guard_ready {image : Image} {base : Val} (c : Invocation image base)
    (pc : (framed c.cpu).rip = base + 14#64) (live : (framed c.cpu).ms = none) :
    Ready c.authority (framed c.cpu) Qualified.guardCode := by
  have cap : capacityRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  apply capacity_ready _ c.wrapper_authority pc live
  simpa [capacityRegion] using readable_word c cap 0 (by change _ ≤ 8; decide)

private theorem guard_pass {image : Image} {base : Val} (c : Invocation image base)
    (pc : (framed c.cpu).rip = base + 14#64) (live : (framed c.cpu).ms = none) :
    X86.run Qualified.guardCode (framed c.cpu) = passed (framed c.cpu) := by
  have cap : capacityRegion c.cpu ∈ sharedRegions image base c.cpu := by simp [sharedRegions]
  have stack : ownedStack c.cpu ∈ exclusiveRegions c.cpu := by simp [exclusiveRegions]
  have arg : (framed c.cpu).regs.get .rdx = c.cpu.regs.get .rdx :=
    entered_frame_register .key c.cpu .rdx (by decide)
  have equal : (framed c.cpu).mem.readSize .q ((framed c.cpu).regs.get .rdx) =
      c.cpu.mem.readSize .q (c.cpu.regs.get .rdx) := by
    rw [arg]
    apply word_frame
    intro i hi
    exact framed_frame c _ (fun hit => c.borrow _ stack _ cap _
      ⟨hit, caller_region_contains_offset _ (c.valid _ (List.mem_append_left _ cap)) i hi⟩)
  have target : canonical ((framed c.cpu).rip + 150#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact (c.wrapper_authority.code 164 (by rw [chunk_span]; decide)).1
  have enough := c.enough
  rw [← equal] at enough
  rw [Qualified.guard_effect _ live target, if_neg (Nat.not_lt.mpr enough)]
  rfl

def preludeEvents (s : Cpu) : List Event :=
  (((rangeEvents (saveCode .key) s ++ rangeEvents Qualified.guardCode (framed s)) ++ rangeEvents metadataCode (passed (framed s))) ++
    rangeEvents domainCode (annotated s)) ++ rangeEvents blobArguments (prefixed s)

set_option maxHeartbeats 2200000 in
theorem wrapper_enters_blob {image : Image} {base : Val} (c : Invocation image base) :
    ∃ trace, LinkedReplay (family image base) c.authority c.cpu trace (blobStart c.cpu) ∧ trace.length = 26 ∧ trace = preludeEvents c.cpu := by
  have checks := checked_entry_parts image
  have root := c.wrapper_authority
  obtain ⟨save, first, l₁, t₁⟩ := replay_sequence checks.1 (by simpa using c.pc) root c.loaded (prologue_ready c)
  rw [save_effect image c.cpu c.live] at first
  have atGuard : (framed c.cpu).rip = base + 14#64 := by
    rw [framed, entered_frame_pc, c.pc]
    rfl
  have live : (framed c.cpu).ms = none := (entered_frame_live .key c.cpu).trans c.live
  obtain ⟨guardEvents, guardRun, gLen, gTrace⟩ := replay_sequence (checked_capacity_paths image).1
    atGuard root (first.keeps_code root c.loaded) (guard_ready c atGuard live)
  rw [guard_pass c atGuard live] at guardRun
  have saved := first.append guardRun
  have atMeta : (passed (framed c.cpu)).rip = base + 27#64 := by
    change (framed c.cpu).rip + 13#64 = _
    rw [atGuard, BitVec.add_assoc]
    rfl
  obtain ⟨metadata, second, l₂, t₂⟩ := replay_sequence checks.2.1 atMeta root (saved.keeps_code root c.loaded)
    (metadata_ready c (passed (framed c.cpu)) atMeta live (entered_frame_register .key c.cpu .rdx (by decide)))
  rw [metadata_run (passed (framed c.cpu)) live] at second
  change LinkedReplay (family image base) c.authority (passed (framed c.cpu)) metadata (annotated c.cpu) at second
  have atDomain : (annotated c.cpu).rip = base + 64#64 := by rw [annotated_pc, c.pc]
  have liveAtDomain : (annotated c.cpu).ms = none := live
  have head := saved.append second
  have d := fork_domain_from_initial c
  obtain ⟨domain, third, l₃, t₃⟩ := replay_sequence checks.2.2.1 atDomain root
    (head.keeps_code root c.loaded) (domain_ready c _ atDomain liveAtDomain (annotated_regs c.cpu).2.2.2)
  rw [domain_effect base _ liveAtDomain atDomain d.1 d.2] at third
  change LinkedReplay (family image base) c.authority (annotated c.cpu) domain (prefixed c.cpu) at third
  have past := head.append third
  have atArgs : (prefixed c.cpu).rip = base + 108#64 := by
    change (annotated c.cpu).rip + 44#64 = _
    rw [atDomain, BitVec.add_assoc]
    rfl
  have liveAtArgs : (prefixed c.cpu).ms = none := live
  obtain ⟨args, fourth, l₄, t₄⟩ := replay_sequence checks.2.2.2 atArgs root
    (past.keeps_code root c.loaded) (blob_arguments_ready c _ atArgs liveAtArgs)
  rw [blob_argument_effect _ liveAtArgs] at fourth
  refine ⟨_, past.append fourth, ?_, ?_⟩
  · simp [gLen, Qualified.guardCode, l₁, l₂, l₃, l₄, saveCode, metadataCode, domainCode, blobArguments,
      Crypto.HMACSHA256.X86_64.saveSlots]
  · simp only [gTrace, t₁, t₂, t₃, t₄, preludeEvents]

end Crypto.Kzg.Challenge.X86_64
