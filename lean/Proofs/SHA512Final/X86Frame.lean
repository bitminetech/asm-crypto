import Proofs.SHA512Final.X86Digest
import Proofs.SHA512Blocks.X86OrdinaryFinalRestoration

namespace Crypto.SHA512Final.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.Reference.SHA512Final (Input)
open Crypto.SHA512Block.X86_64
open Crypto.SHA512Blocks.X86_64 (returned)
open Crypto.SHA512Blocks.X86_64.Caller (digestCore RepairedFinalAccess fragmentKeepsByte
  resetIndex clearKeepsByte lengthWords)
open Crypto.SHA512OneShot.X86_64 (clearIndex clearPrefix_effect lengthRead_effect length_keepsReg)

structure FrameGaps (s : Cpu) (p : Val) : Prop where
  work : 696 ≤ (p - (s.regs.get .rsp - 760#64)).toNat
  count : 8 ≤ (p - (s.regs.get .rsp - 56#64)).toNat
  link : 8 ≤ (p - (s.regs.get .rsp - 64#64)).toNat
  hash : 64 ≤ (p - s.regs.get .rdi).toNat
  buffer : 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat

theorem clear_frame_byte {base authority s input back} (entry : BorrowEntry base authority s input)
    (returned : ExtraReturn base s back) (p : Val) (far : 128 ≤ (p - (s.regs.get .rdi + 72#64)).toNat) :
    (Crypto.SHA512OneShot.X86_64.clearPrefix (run [clearIndex] back) 14).mem.read p = back.mem.read p := by
  let start := run [clearIndex] back
  have reset := resetIndex back returned.live
  have pc : start.rip = base + 97#64 := by rw [reset.2.1, returned.pc, BitVec.add_assoc]; rfl
  have canonicalPC : canonical start.rip = true := by rw [pc]; exact (entry.code.code 97 (by decide +kernel)).1
  have data : start.regs.get .r12 = s.regs.get .rdi + 72#64 :=
    ((congrArg (·.get .r12) reset.1).trans (Regs.get_set_ne _ .rcx .r12 _ (by decide))).trans returned.buffer
  have index : start.regs.get .rcx = 0#64 := (congrArg (·.get .rcx) reset.1).trans (Regs.get_set_same _ _ _)
  have effect := clearPrefix_effect start index reset.2.2.1 canonicalPC 14 (by decide)
  have outside : 112 ≤ (p - start.regs.get .r12).toNat := by rw [data]; exact (by decide : 112 ≤ 128).trans far
  have cleared : (Crypto.SHA512OneShot.X86_64.clearPrefix start 14).mem.read p = start.mem.read p :=
    (congrArg (fun m : Mem => m.read p) effect.memory).trans (clearKeepsByte _ _ p outside 14 (by decide))
  exact cleared.trans (congrArg (fun m : Mem => m.read p) reset.2.2.2)

theorem compression_frame_byte {base authority s stage extra} (placed : FinalDigestDispatch base authority s stage extra)
    (sub : Crypto.SHA512Blocks.X86_64.Subcall (digestCore extra stage) 1#64)
    (p : Val) (workGap : 696 ≤ (p - (s.regs.get .rsp - 760#64)).toNat)
    (hashGap : 64 ≤ (p - s.regs.get .rdi).toNat) :
    (Crypto.SHA512Blocks.X86_64.returned 1 (digestCore extra stage)).mem.read p =
      (digestCore extra stage).mem.read p := by
  let core := digestCore extra stage
  have work : Crypto.Poly1305.X86_64.callerStack core 648#64 = s.regs.get .rsp - 760#64 := by
    unfold Crypto.Poly1305.X86_64.callerStack
    rw [show core.regs.get .rsp = _ from placed.geometry.stack, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have hash : hashAddress core = s.regs.get .rdi := placed.geometry.state
  exact sub.result.outside p (by rw [work]; exact workGap) (by rw [hash]; exact hashGap)

private theorem frame_chain (out warmed back core chosen : Mem) (p : Val)
    (h₁ : out.read p = warmed.read p) (h₂ : warmed.read p = back.read p)
    (h₃ : back.read p = core.read p) (h₄ : core.read p = chosen.read p) :
    out.read p = chosen.read p := h₁.trans (h₂.trans (h₃.trans h₄))

private theorem length_keeps {base authority s input} (entry : BorrowEntry base authority s input) (p : Val)
    (gap : FrameGaps s p) : (lengthReady s input).mem.read p = (selected s input).mem.read p := by
  by_cases short : input.count.toNat % 128 < 112
  · exact congrArg (fun st : Cpu => st.mem.read p) (show lengthReady s input = selected s input from if_pos short)
  · have long := Nat.le_of_not_gt short
    have same : lengthReady s input = clearAfterExtra s input := if_neg short
    exact frame_chain (lengthReady s input).mem (clearAfterExtra s input).mem
      (returned 1 (digestCore true (selected s input))).mem (digestCore true (selected s input)).mem (selected s input).mem p
      (congrArg (fun st : Cpu => st.mem.read p) same)
      (@clear_frame_byte base authority s input (returned 1 (digestCore true (selected s input))) entry
        (extra_return entry long) p gap.buffer)
      (compression_frame_byte (extra_block entry long).placed (extra_block entry long).borrow p gap.work gap.hash)
      (digest_keeps_other (extra_block entry long).placed (selection entry.toEntry).live
        (selection entry.toEntry).stack p gap.count gap.link)

private theorem length_stores_keep (ready : Cpu) (len buffer p : Val) (alive : ready.ms = none)
    (count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = len)
    (address : ready.regs.get .r12 = buffer) (gap : 128 ≤ (p - buffer).toNat) :
    (lengthWords ready).mem.read p = ready.mem.read p := by
  have read := lengthRead_effect ready alive len count
  have write := finalLengthStore_effect (finalLengthReady ready) read.live
  let anchor := (finalLengthReady ready).regs.get .r12
  have start : anchor = buffer := read.base.trans address
  have keep (n : Nat) (fit : n + 8 ≤ 128) : 8 ≤ (p - (anchor + BitVec.ofNat 64 n)).toNat := by
    rw [start]
    exact Crypto.SHA512OneShot.frameOffset p _ n 128 8 (by omega) (by omega) gap
  have memory : (lengthWords ready).mem = _ := write.memory
  exact (congrArg (fun mem : Mem => mem.read p) memory).trans
    ((store64_outside _ _ _ p (keep 120 (by decide))).trans
      ((store64_outside _ _ _ p (keep 112 (by decide))).trans (congrArg (fun mem : Mem => mem.read p) read.memory)))

private theorem emit_keeps_at {base authority s input back} (entry : DigestEntry base authority s input)
    (prior : DigestReadyAt base authority s back) (p : Val) (outside : ¬(digest s).Contains p) :
    (run finalEmitCode back).mem.read p = back.mem.read p := by
  apply fragmentKeepsByte prior.emission p
  intro a seen isWrite landed
  obtain ⟨i, fit, hit | write⟩ := finalEmit_data back prior.live a seen
  · rw [hit] at isWrite
    cases isWrite
  · rw [write] at landed
    obtain ⟨j, fits, address⟩ := landed
    have here : p = s.regs.get .rsi + BitVec.ofNat 64 (8 * i + j) := by
      rw [address, digestTarget, prior.output, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact outside (here ▸ caller_region_contains_offset _ entry.digestValid _
      (by change j < 8 at fits; change i < 8 at fit; change 8 * i + j < 64; omega))

theorem emit_keeps {base authority s input} (entry : DigestEntry base authority s input) (p : Val)
    (outside : ¬(digest s).Contains p) :
    (emitted s input).mem.read p = (digestSite s input).mem.read p :=
  @emit_keeps_at base authority s input (digestSite s input) entry (digest_ready entry) p outside

private theorem frame_encoded_live_stack (ready : Cpu) (count : Val) (live : ready.ms = none)
    (given : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = count) :
    (lengthWords ready).ms = none ∧ (lengthWords ready).regs.get .rsp = ready.regs.get .rsp :=
  ⟨(finalLengthStore_effect (finalLengthReady ready) (lengthRead_effect ready live count given).live).live,
    length_keepsReg ready live count given .rsp (by decide) (by decide)⟩

private theorem last_frame_chain {base : Val} {authority : Authority} {s ready : Cpu}
    (stage : FinalDigestDispatch base authority s (lengthWords ready) false)
    (sub : Crypto.SHA512Blocks.X86_64.Subcall (digestCore false (lengthWords ready)) 1#64)
    (length : Val) (live : ready.ms = none) (sp : ready.regs.get .rsp = s.regs.get .rsp - 56#64)
    (count : ready.mem.readSize .q (ready.regs.get .rbx + 64#64) = length)
    (buffer : ready.regs.get .r12 = s.regs.get .rdi + 72#64)
    (p : Val) (gap : FrameGaps s p) :
    (returned 1 (digestCore false (lengthWords ready))).mem.read p = ready.mem.read p := by
  have width := frame_encoded_live_stack ready length live count
  exact (compression_frame_byte stage sub p gap.work gap.hash).trans
    ((digest_keeps_other stage width.1 (width.2.trans sp) p gap.count gap.link).trans
      (length_stores_keep ready length _ p live count buffer gap.buffer))

private theorem length_frame_byte {base authority s input} (entry : BorrowEntry base authority s input)
    (p : Val) (gap : FrameGaps s p) :
    (digestSite s input).mem.read p = (lengthReady s input).mem.read p :=
  @last_frame_chain base authority s (lengthReady s input)
    (last_dispatch entry).placed (last_dispatch entry).borrow input.count
    (length_ready entry).live (length_ready entry).stack
    ((congrArg (fun q : Val => (lengthReady s input).mem.readSize .q (q + 64#64))
      (length_ready entry).state).trans (length_ready entry).count) (length_ready entry).buffer p gap

set_option maxRecDepth 8192 in
theorem emitted_keeps_frame {base authority s input} (entry : DigestEntry base authority s input) (p : Val)
    (gap : FrameGaps s p) (outside : ¬(digest s).Contains p) :
    (emitted s input).mem.read p = (finalSaved s).mem.read p :=
  frame_chain (emitted s input).mem (digestSite s input).mem (lengthReady s input).mem
    (selected s input).mem (finalSaved s).mem p
    (emit_keeps entry p outside) (length_frame_byte entry.toBorrowEntry p gap)
    (length_keeps entry.toBorrowEntry p gap) ((selection entry.toEntry).outside p gap.buffer)

end Crypto.SHA512Final.X86_64
