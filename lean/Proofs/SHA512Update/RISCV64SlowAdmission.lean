import Proofs.SHA512Update.RISCV64BufferAdmission
import Proofs.SHA512Update.RISCV64UnalignedTail

namespace Crypto.SHA512Update.RISCV64

open Crypto.RISCV64 (CPU Addr Access Width Instruction)
open Crypto.RISCV64.SailPort (ChunkPacked RAMWindow)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (SegmentAccess)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedPhase BorrowedSailTrace CallerText forwardEven segmentFromLoadedText borrowedSegment_observed)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.SHA512CallerRebindImage.RISCV64 (update)
open Crypto.Keccak256 (byteLength)

abbrev UpdateText := CallerText update

set_option maxRecDepth 8192 in
theorem slow_gate_at {base : Addr} {t : CPU}
    (text : UpdateText base (byteLength update + 2) t)
    (pc : t.pc = base + 222#64) (even : base.toNat % 2 = 0) :
    SegmentAccess slowGateImage slowGate t (slowGated t) := by
  have split : update.take 82 ++ slowGateImage ++ update.drop 84 = update := by decide +kernel
  exact segmentFromLoadedText base (update.take 82) slowGateImage (update.drop 84) slowGate
    pc (pc.symm ▸ forwardEven base 222 even (by decide))
    (by rw [split]; exact text.loaded) (byteLength update + 2) text.ram text.exec
    (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)

structure SlowSite (base : Addr) (s stage : CPU) (message : Crypto.Reference.ByteList) (index : Nat) : Prop where
  pc : stage.pc = base + 222#64
  context : stage.reg 8#5 = s.reg 10#5
  stack : stage.reg 2#5 = s.reg 2#5 - 112#64
  source : stage.reg 9#5 = s.reg 11#5 + BitVec.ofNat 64 (message.offset + index)
  enough : 128 ≤ (stage.reg 18#5).toNat
  fit : index + 128 ≤ message.bytes.size

private theorem unalignedEvents (s : CPU) :
    dataEvents unalignedByte s = [.read (s.reg 9#5) .byte, .write (s.reg 7#5) .byte] := by
  simp (config := {decide := true}) [unalignedByte, dataEvents, Crypto.SHA512Block.RISCV64.scalar,
    Op.step, Op.accesses, Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step,
    Instruction.step, Crypto.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses, CPU.advance, CPU.put, CPU.write, CPU.reg, Crypto.RISCV64.Width.store]

private theorem unalignedRights (s : CPU) (n : Nat) (p : Addr) :
    (unalignedPrefix s n).mem.canWrite p 1 = s.mem.canWrite p 1 ∧
      (s.mem.canRead p 1 = true → (unalignedPrefix s n).mem.canRead p 1 = true) := by
  induction n with
  | zero => exact ⟨rfl, id⟩
  | succ n ih =>
    have step := execute_grants unalignedByte (unalignedPrefix s n) p 1
    exact ⟨step.1.trans ih.1, fun h => step.2 (ih.2 h)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2500000 in
set_option backward.isDefEq.respectTransparency true in
attribute [local irreducible] Crypto.SHA512Blocks.RISCV64.returned in
theorem CallerMemory.slow_admission {base s phase message extent index events}
    (c : CallerMemory base s message extent) (g : SlowSite base s phase message index)
    (path : BorrowedSailTrace (updateScope base s extent).protected s events phase) :
    SlowRound base phase := by
  let gated := slowGated phase
  let start := slowStarted phase
  let copied := slowCopied phase
  let prepared := slowPrepared phase
  let ret := slowReturned phase
  let src := regionSlice (descriptorRegion s extent) (message.offset + index) 128
  let dst := regionSlice (contextRegion s) 72 128
  have even : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  have text := c.updateCode.native path
  have gate := slow_gate_at text g.pc even
  have gatedText := text.segment gate slowGate_checked.1 rfl
  have gatedPC : gated.pc = base + 230#64 := by
    unfold gated slowGated
    rw [slow_gate_effect, if_neg (Nat.not_lt.mpr g.enough)]
    change phase.pc + 8#64 = _
    rw [g.pc, BitVec.add_assoc]
    rfl
  have setupSplit : update.take 84 ++ slowSetupImage ++ update.drop 85 = update := by decide +kernel
  have setup : SegmentAccess slowSetupImage slowSetup gated start :=
    segmentFromLoadedText base (update.take 84) slowSetupImage (update.drop 85) slowSetup gatedPC
      (gatedPC.symm ▸ forwardEven base 230 even (by decide))
      (by rw [setupSplit]; exact gatedText.loaded) (byteLength update + 2) gatedText.ram gatedText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have setupText := gatedText.segment setup slowSetup_checked.1 rfl
  have effect := slow_start g.enough
  have startPC : start.pc = base + 234#64 := by
    rw [show start.pc = _ from effect.1, g.pc, BitVec.add_assoc]
    rfl
  have fromSrc : start.reg 9#5 = src.base := (effect.2.2.2.2 9 (by decide) (by decide)).trans g.source
  have toDst : start.reg 7#5 = dst.base := effect.2.2.2.1.trans (congrArg (· + 72#64) g.context)
  have sf : message.offset + index + 128 ≤ (descriptorRegion s extent).bytes := by
    change message.offset + index + 128 ≤ extent
    have hx := c.layout.2.2.1
    have hy := c.layout.2.2.2
    have hz := c.fits
    have hw := g.fit
    omega
  have df : 72 + 128 ≤ (contextRegion s).bytes := by change 200 ≤ 200; decide
  have sv := regionSlice_valid _ _ _ c.descriptor_valid sf
  have dv := regionSlice_valid _ _ _ c.context_valid df
  have source (i : Nat) (hi : i < 128) : (descriptorRegion s extent).Contains (src.base + BitVec.ofNat 64 i) :=
    regionSlice_inside _ _ _ c.descriptor_valid sf _ (caller_region_contains_offset src sv i hi)
  have target (i : Nat) (hi : i < 128) : (contextRegion s).Contains (dst.base + BitVec.ofNat 64 i) :=
    regionSlice_inside _ _ _ c.context_valid df _ (caller_region_contains_offset dst dv i hi)
  have apart (i : Nat) (hi : i < 128) : 128 ≤ (src.base + BitVec.ofNat 64 i - dst.base).toNat :=
    caller_outside_delta dst dv _ (fun h => c.contextDescriptor _
      ⟨regionSlice_inside _ _ _ c.context_valid df _ h, source i hi⟩)
  have distinct (i : Nat) (hi : i < 128) : 128 ≤ (start.reg 9#5 + BitVec.ofNat 64 i - start.reg 7#5).toNat := by
    rw [fromSrc, toDst]
    exact apart i hi
  have effectStart (i : Nat) (hi : i ≤ 128) :=
    unaligned_prefix_effect start effect.2.2.1 distinct i hi
  have move (i : Nat) (hi : i < 128) (t : UpdateText base (byteLength update + 2) (unalignedPrefix start i)) :
      SegmentAccess unalignedByteImage unalignedByte (unalignedPrefix start i)
        (execute unalignedByte (unalignedPrefix start i)) := by
    let mid := unalignedPrefix start i
    have atByte := effectStart i hi.le
    have cursor : mid.pc = base + 234#64 := by
      rw [atByte.cursor, if_neg (Nat.ne_of_lt hi), BitVec.add_zero]
      exact startPC
    have split : update.take 85 ++ unalignedByteImage ++ update.drop 91 = update := by decide +kernel
    have grant (a : Access) (h : a ∈ dataEvents unalignedByte mid) :
        a.permitted mid.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
      rw [unalignedEvents, atByte.source, atByte.dest, fromSrc, toDst] at h
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at h
      rcases h with rfl | rfl
      · refine ⟨?_, (c.descriptorRAM.offset sf (by decide)).offset (k := i) (size := 1) (by omega) (by decide)⟩
        have read : start.mem.canRead (src.base + BitVec.ofNat 64 i) 1 = true := by
          rw [show start.mem = _ from effect.2.1]
          exact path.keepsRead _ _ (c.descriptorRead _ (source i hi))
        simpa [Access.permitted, Width.bytes, Nat.mod_one] using (unalignedRights start i _).2 read
      · refine ⟨?_, (c.contextRAM.offset df (by decide)).offset (k := i) (size := 1) (by omega) (by decide)⟩
        have write : start.mem.canWrite (dst.base + BitVec.ofNat 64 i) 1 = true := by
          rw [show start.mem = _ from effect.2.1]
          change phase.mem.allPerm (fun p => p.w && !p.x) _ 1 = true
          rw [allPerm_eq_of_perm path.permissions]
          exact c.contextWrite _ (target i hi)
        simpa [Access.permitted, Width.bytes, Nat.mod_one] using (unalignedRights start i _).1.trans write
    exact segmentFromLoadedText base (update.take 85) unalignedByteImage (update.drop 91) unalignedByte cursor
      (cursor.symm ▸ forwardEven base 234 even (by decide))
      (by rw [split]; exact t.loaded) (byteLength update + 2) t.ram t.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel) (fun a h => (grant a h).1) (fun a h => (grant a h).2)
  have copying (i : Nat) (hi : i ≤ 128) : UpdateText base (byteLength update + 2) (unalignedPrefix start i) := by
    induction i with
    | zero => exact setupText
    | succ i ih =>
      have before := ih (by omega)
      exact before.segment (move i (by omega) before) unaligned_checked.1 rfl
  have place : UnalignedPlacement start := ⟨fun i hi => move i hi (copying i hi.le)⟩
  have last := effectStart 128 (by decide)
  have copiedPC : copied.pc = base + 252#64 := by
    rw [show copied.pc = _ from last.cursor, if_pos rfl, startPC, BitVec.add_assoc]
    rfl
  have copiedText := copying 128 (by decide)
  have prepSplit : update.take 91 ++ slowAdvanceImage ++ update.drop 92 = update := by decide +kernel
  have advance : SegmentAccess slowAdvanceImage slowAdvance copied prepared :=
    segmentFromLoadedText base (update.take 91) slowAdvanceImage (update.drop 92) slowAdvance copiedPC
      (copiedPC.symm ▸ forwardEven base 252 even (by decide))
      (by rw [prepSplit]; exact copiedText.loaded) (byteLength update + 2) copiedText.ram copiedText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  have traceA := borrowedSegment_observed gate slowGate_checked.1 slowGate_checked.2 slowGate_decode
    (c.permissions.preserved path.permissions)
  have pathA := path.append traceA
  have traceB := borrowedSegment_observed setup slowSetup_checked.1 slowSetup_checked.2 slowSetup_decode
    (c.permissions.preserved pathA.permissions)
  have pathB := pathA.append traceB
  obtain ⟨_, bytes⟩ := BorrowedPhase.fromSeed (unaligned_prefix_borrowed place 128 (by decide))
    (c.permissions.preserved pathB.permissions)
  have pathC := pathB.append bytes
  have traceD := borrowedSegment_observed advance slowAdvance_checked.1 slowAdvance_checked.2 slowAdvance_decode
    (c.permissions.preserved pathC.permissions)
  have ready := pathC.append traceD
  have prePC : prepared.pc = base + 256#64 := by
    rw [show prepared = _ from slow_advance_effect copied, Crypto.RISCV64.pc_put,
      Crypto.RISCV64.pc_advance, copiedPC, BitVec.add_assoc]
    rfl
  have control (r : Crypto.RISCV64.Reg) (a : r ≠ 18#5) (b : r ≠ 5#5) (d : r ≠ 7#5)
      (e : r ≠ 9#5) (f : r ≠ 28#5) (z : r ≠ 0#5) : prepared.reg r = phase.reg r := by
    rw [show prepared = _ from slow_advance_effect copied, Crypto.RISCV64.reg_put, if_neg a, if_neg (show r ≠ 0 from z),
      Crypto.RISCV64.reg_advance]
    exact (last.regs r b d e f).trans (effect.2.2.2.2 r b d)
  have compression := c.buffer_admission .unaligned ready prePC
    ((control 8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g.context)
    ((control 2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans g.stack)
  have rights := c.permissions.preserved ready.permissions
  obtain ⟨_, compute, _, _⟩ := BufferSite.unaligned.compression_matched compression.args compression.args
    compression.dispatch compression.dispatch compression.compressor compression.compressor rights rights
    ⟨rfl, fun _ _ => rfl⟩
  have retText := c.updateCode.native (ready.append compute)
  have retPC : ret.pc = base + 272#64 := (BufferSite.unaligned.resume_effect compression prePC).2
  have retSplit : update.take 98 ++ slowBackImage ++ update.drop 99 = update := by decide +kernel
  have back : SegmentAccess slowBackImage slowBack ret (slowNext phase) :=
    segmentFromLoadedText base (update.take 98) slowBackImage (update.drop 99) slowBack retPC
      (retPC.symm ▸ forwardEven base 272 even (by decide))
      (by rw [retSplit]; exact retText.loaded) (byteLength update + 2) retText.ram retText.exec
      (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
      (by change ∀ a ∈ [], _; simp) (by change ∀ a ∈ [], _; simp)
  exact ⟨g.pc, g.enough, fun i hi => by rw [g.source, g.context]; exact apart i hi,
    gate, setup, place, advance, compression, back⟩

end Crypto.SHA512Update.RISCV64
