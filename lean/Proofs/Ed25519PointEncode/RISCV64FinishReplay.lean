import Proofs.Ed25519PointEncode.RISCV64FinishValue

namespace Crypto.Ed25519.PointEncode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Keccak256 (byteLength)
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedPhase borrowedSegmentFromPermissions
  segmentFromLoadedText forwardEven)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

def finishEvents (s : CPU) : List Access :=
  [.read (s.reg 2#5) .double, .read (s.reg 2#5 + 56#64) .double,
    .read (s.reg 2#5 + 32#64) .double, .write (s.reg 8#5) .double,
    .read (s.reg 2#5 + 40#64) .double, .write (s.reg 8#5 + 8#64) .double,
    .read (s.reg 2#5 + 48#64) .double, .write (s.reg 8#5 + 16#64) .double,
    .read (s.reg 2#5 + 56#64) .double, .write (s.reg 8#5 + 24#64) .double,
    .write (s.reg 8#5 + 24#64) .double]

private def outputEvents (s : CPU) (i : Nat) : List Access :=
  [.read (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) .double,
    .write (s.reg 8#5 + BitVec.ofNat 64 (8 * i)) .double]

private theorem output_data (s : CPU) (i : Nat) :
    dataEvents (encodeOutputWord i) s = outputEvents s i := by
  simp (config := {decide := true}) [dataEvents, encodeOutputWord, outputEvents, Crypto.Poly1305.RISCV64.scalar,
    Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private theorem copy_regs (s : CPU) (n : Nat) (r : BitVec 5) (keep : r ≠ 5#5) :
    (copyWords s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have split : copyWords s (n + 1) = execute (encodeOutputWord n) (copyWords s n) := by
      simp only [copyWords, List.range_succ, List.flatMap_append, List.flatMap_singleton, execute_append]
    rw [split, (outputWordEffect (copyWords s n) n).2 r keep, ih]

private theorem copy_data (s : CPU) (n : Nat) :
    dataEvents ((List.range n).flatMap encodeOutputWord) s = (List.range n).flatMap (outputEvents s) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [List.range_succ, List.flatMap_append, List.flatMap_singleton, dataEvents_append, ih, output_data]
    change _ ++ outputEvents (copyWords s n) n = _
    rw [outputEvents, copy_regs _ _ _ (by decide), copy_regs _ _ _ (by decide)]
    rfl

private theorem sign_start_data (s : CPU) :
    dataEvents signWordStart s = [.read (s.reg 2#5) .double, .read (s.reg 2#5 + 56#64) .double] := by
  simp (config := {decide := true}) [dataEvents, signWordStart, encodeFinishCode, Crypto.Poly1305.RISCV64.scalar, Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step]

private theorem sign_end_data (s : CPU) :
    dataEvents signStore s = [.write (s.reg 8#5 + 24#64) .double] := rfl

attribute [local irreducible] signWordStart

set_option maxRecDepth 12000 in
theorem finish_data (s : CPU) : dataEvents encodeFinishCode s = finishEvents s := by
  have code : encodeFinishCode = signWordStart ++ (List.range 4).flatMap encodeOutputWord ++ signStore := by
    unfold signWordStart
    rfl
  rw [code, dataEvents_append, dataEvents_append, sign_start_data, copy_data, execute_append, sign_end_data]
  have copyStack : (execute ((List.range 4).flatMap encodeOutputWord) (execute signWordStart s)).reg 8#5 =
      (signReady s).reg 8#5 := copy_regs (signReady s) 4 8#5 (by decide)
  rw [copyStack, (signReady_effect s).2.2.1]
  have copy : outputEvents (execute signWordStart s) = outputEvents s := by
    change outputEvents (signReady s) = outputEvents s
    funext i
    simp only [outputEvents, (signReady_effect s).2.2.1, (signReady_effect s).2.2.2.1]
  rw [copy]
  simp [finishEvents, outputEvents, show List.range 4 = [0, 1, 2, 3] from rfl]

theorem finishDecode (m : Machine) (n : Nat) (profile : DecodeProfile m)
    (bound : n < encodeFinishImage.length) : ChunkImageDecodeAt polyInstruction decodeChunk encodeFinishImage m n := by
  have endAt : 35 + encodeFinishImage.length ≤ instructions.length := by decide +kernel
  have inWhole : 35 + n < instructions.length := by omega
  have member : 35 + n ∈ checkedEd25519PointEncodeStarts := by
    rw [← Option.some.inj ed25519pointencodeDecodeStartsComplete]
    exact List.mem_range.mpr inWhole
  have agrees := ed25519pointencodeDecodeAtStarts m profile (35 + n) member
  have chunk : encodeFinishImage[n]! = instructions[35 + n]! := by
    rw [getElem!_pos encodeFinishImage n bound, getElem!_pos instructions _ inWhole]
    unfold encodeFinishImage encodeInstructions
    rw [List.getElem_take, List.getElem_drop]
  unfold ChunkImageDecodeAt at agrees ⊢
  simpa only [chunk] using agrees

theorem finish_placement {base : Addr} {s : CPU} (text : CallerText encodeInstructions base 158 s)
    (even : base.toNat % 2 = 0) (pc : s.pc = base + 88#64)
    (allowed : ∀ a ∈ finishEvents s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2) :
    SegmentAccess encodeFinishImage encodeFinishCode s (encodedPointStored s) := by
  let pre := encodeInstructions.take 35
  let tail := encodeInstructions.drop 48
  have decomposition : pre ++ encodeFinishImage ++ tail = encodeInstructions := by decide +kernel
  have span : byteLength pre = 88 := by decide +kernel
  exact segmentFromLoadedText base pre encodeFinishImage tail encodeFinishCode
    (by rwa [span]) (pc.symm ▸ forwardEven base 88 even (by decide))
    (by rw [decomposition]; exact text.loaded)
    158 text.ram text.exec (by decide +kernel) (by unfold ChunkPacked; decide +kernel)
    (fun a h => (allowed a (finish_data s ▸ h)).1) (fun a h => (allowed a (finish_data s ▸ h)).2)

theorem finish_path {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText encodeInstructions base 158 s)
    (even : base.toNat % 2 = 0) (pc : s.pc = base + 88#64)
    (allowed : ∀ a ∈ finishEvents s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (permissions : ScopedPermissions scope s.mem) :
    BorrowedPhase scope.protected s (encodedPointStored s) :=
  borrowedSegmentFromPermissions (finish_placement text even pc allowed)
    (by decide +kernel) (by decide +kernel) finishDecode permissions

private theorem finishRead {s : CPU} (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 208)
    (off : Nat) (fit : off + 8 ≤ 208) (aligned : off % 8 = 0) :
    let a := Access.read (s.reg 2#5 + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let word := stack.slice off 8 fit aligned (by decide)
  refine ⟨?_, word.ram⟩
  change (((s.reg 2#5 + BitVec.ofNat 64 off).toNat % 8 == 0) &&
    s.mem.canRead (s.reg 2#5 + BitVec.ofNat 64 off) 8) = true
  rw [word.aligned, word.readable]
  rfl

private theorem finishWrite {s : CPU}
    (ram : RAMWindow (s.reg 8#5) 32) (aligned : (s.reg 8#5).toNat % 8 = 0)
    (write : ∀ i < 32, s.mem.canWrite (s.reg 8#5 + BitVec.ofNat 64 i) 1 = true)
    (off : Nat) (fit : off + 8 ≤ 32) (multiple : off % 8 = 0) :
    let a := Access.write (s.reg 8#5 + BitVec.ofNat 64 off) .double
    a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  let addr := s.reg 8#5 + BitVec.ofNat 64 off
  have readableOff : addr.toNat % 8 = 0 := by
    refine aligned_add _ _ aligned ?_
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega), multiple]
  have writable : s.mem.canWrite addr 8 = true := by
    apply Crypto.ARM64.Imported.caller_write_of_bytes
    intro j small
    rw [show addr = _ from rfl, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact write _ (by omega)
  refine ⟨?_, ram.offset fit (show 0 < 8 by decide)⟩
  change ((addr.toNat % 8 == 0) && s.mem.canWrite addr 8) = true
  rw [readableOff, writable]
  rfl

theorem finishGrants {s : CPU}
    (stack : Crypto.Ed25519.FePow.RISCV64.ByteArea s (s.reg 2#5) 208)
    (ram : RAMWindow (s.reg 8#5) 32) (aligned : (s.reg 8#5).toNat % 8 = 0)
    (write : ∀ i < 32, s.mem.canWrite (s.reg 8#5 + BitVec.ofNat 64 i) 1 = true) :
    ∀ a ∈ finishEvents s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2 := by
  intro a found
  simp only [finishEvents, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl)
  · simpa only [BitVec.add_zero] using finishRead stack 0 (by decide) (by decide)
  · exact finishRead stack 56 (by decide) (by decide)
  · exact finishRead stack 32 (by decide) (by decide)
  · simpa only [BitVec.add_zero] using finishWrite ram aligned write 0 (by decide) (by decide)
  · exact finishRead stack 40 (by decide) (by decide)
  · exact finishWrite ram aligned write 8 (by decide) (by decide)
  · exact finishRead stack 48 (by decide) (by decide)
  · exact finishWrite ram aligned write 16 (by decide) (by decide)
  · exact finishRead stack 56 (by decide) (by decide)
  · exact finishWrite ram aligned write 24 (by decide) (by decide)
  · exact finishWrite ram aligned write 24 (by decide) (by decide)

private theorem linear_pc (ops : List Op) (all : ops.all Op.linear = true) (s : CPU) :
    (execute ops s).pc = s.pc + BitVec.ofNat 64 (ops.map Op.width).sum := by
  induction ops generalizing s with
  | nil => simp [execute]
  | cons op tail ih =>
    obtain ⟨head, rest⟩ := Bool.and_eq_true_iff.mp all
    change (execute tail (op.step s)).pc = _
    rw [ih rest, op.linear_pc head, List.map_cons, List.sum_cons, BitVec.ofNat_add, BitVec.add_assoc]

theorem finishPC (s : CPU) : (encodedPointStored s).pc = s.pc + 38#64 := by
  exact linear_pc encodeFinishCode (by decide +kernel) s

open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace observePolyCode observePolyCode_length borrowedSegment_observed)

theorem finish_counted {base : Addr} {s : CPU} {scope : BorrowScope}
    (text : CallerText encodeInstructions base 158 s)
    (even : base.toNat % 2 = 0) (pc : s.pc = base + 88#64)
    (allowed : ∀ a ∈ finishEvents s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (permissions : ScopedPermissions scope s.mem) :
    ∃ events, BorrowedSailTrace scope.protected s events (encodedPointStored s) ∧ events.length = 13 ∧ events = (observePolyCode encodeFinishCode s) := by
  refine ⟨_, borrowedSegment_observed (finish_placement text even pc allowed)
    (by decide +kernel) (by decide +kernel) finishDecode permissions, ?_, rfl⟩
  rw [observePolyCode_length]
  rfl

end Crypto.Ed25519.PointEncode.RISCV64
