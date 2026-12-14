import Proofs.KzgCellChallenge.ARMPrepare
import Proofs.KzgCellChallenge.ARMTranscriptHeader
import Proofs.KzgCellChallenge.HashCall

namespace Crypto.Kzg.CellChallenge.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.ARM64 (saveCode writeWords writeWords_word read64_eq_of_cells writeWords_outside)

private theorem request_word {image : Image} {base : Word} (c : Invocation image base) (i : Fin 7) :
    (framed c.cpu).mem.read64 (c.request.base + BitVec.ofNat 64 (8 * i.val)) = c.request.header[i] := by
  rw [← c.encoded.header i]
  apply read64_eq_of_cells
  intro j
  have r : c.request.request ∈ shared c.request (codeRegions image base (c.cpu.readReg64 .x2)) := by simp [shared, RequestLayout.shared]
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact framed_shared c _ ⟨_, r, caller_region_contains_offset _ (c.geometry.valid _ (List.mem_append_left _ r))
    _ (by change 8 * i.val + j.val < 56; have := i.isLt; have := j.isLt; omega)⟩

structure WorkspaceStart {image : Image} {base : Word} (c : Invocation image base) (s : State) : Prop where
  pc : s.pc = base + 128#64
  result : s.readReg64 .x19 = c.cpu.readReg64 .x0
  request : s.readReg64 .x20 = c.request.base
  work : s.readReg64 .x21 = c.cpu.readReg64 .x2
  commitments : s.readReg64 .x22 = BitVec.ofNat 64 c.args.commitments.size
  cells : s.readReg64 .x23 = BitVec.ofNat 64 c.args.entries.size
  cursor : s.readReg64 .x24 = c.cpu.readReg64 .x2 + 72#64
  index : s.readReg64 .x25 = 0#64
  stack : s.sp = c.cpu.sp - 96#64
  running : s.status = .Running
  memory : s.mem =
    writeWords
      (writeWords (framed c.cpu).mem (c.cpu.readReg64 .x2)
        (metadataWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size)) 3)
      (c.cpu.readReg64 .x2 + 24#64)
      (prefixWord (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size)) 6
  shared : ∀ p, c.scope.shared p → s.mem.cells p = c.cpu.mem.cells p
  transcriptHeader : ByteSpan s.mem (c.cpu.readReg64 .x2 + 24#64)
    (header c.args.commitments.size c.args.entries.size)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem prep_serial {image : Image} {base : Word} (c : Invocation image base) :
    WorkspaceStart c (runDecoded (saveCode 96#64 ++ metadata ++ domain) c.cpu) := by
  rw [Crypto.Poly1305.ARM64.run_append, Crypto.Poly1305.ARM64.run_append, frame_effect c]
  let ready := runDecoded metadata (framed c.cpu)
  have counts := writes_metadata (framed c.cpu) (metadata_ready c)
  have prefixed := writes_domain ready (domain_ready c)
  have m : ready.readReg64 .x22 = BitVec.ofNat 64 c.args.commitments.size := by
    rw [counts.m]
    change (framed c.cpu).mem.read64 (c.cpu.readReg64 .x1) = _
    rw [c.requestAddress]
    have first := request_word c 0
    change (framed c.cpu).mem.read64 (c.request.base + 0#64) = BitVec.ofNat 64 c.args.commitments.size at first
    simpa only [BitVec.add_zero] using first
  have n : ready.readReg64 .x23 = BitVec.ofNat 64 c.args.entries.size := by
    rw [counts.n]
    change (framed c.cpu).mem.read64 (c.cpu.readReg64 .x1 + 16#64) = _
    rw [c.requestAddress]
    exact request_word c 2
  have atLoop : (runDecoded domain ready).pc = base + 128#64 := by
    rw [prefixed.pc, counts.pc]
    change c.cpu.pc + 28#64 + 56#64 + 44#64 = _
    rw [c.pc]
    bv_omega
  have work : ready.readReg64 .x21 = c.cpu.readReg64 .x2 := counts.work
  have memory := prefixed.mem
  rw [work, m, n] at memory
  have width := c.args.extent_lt c.geometry.shaLength
  change 72 + 48 * c.args.commitments.size + 2112 * c.args.entries.size < 2 ^ 64 at width
  have mFit : c.args.commitments.size < 2 ^ 64 := by omega
  have nFit : c.args.entries.size < 2 ^ 64 := by omega
  refine ⟨atLoop, prefixed.result.trans counts.result, prefixed.request.trans (counts.request.trans c.requestAddress),
    prefixed.work.trans work, prefixed.m.trans m, prefixed.n.trans n,
    prefixed.cursor.trans (congrArg (· + 72#64) work), prefixed.index,
    prefixed.stack.trans counts.stack, prefixed.status.trans (counts.status.trans c.running), ?_, ?_, ?_⟩
  · rw [memory, counts.mem]
    change _ = _
    have cm := request_word c 0
    have cn := request_word c 2
    change (framed c.cpu).mem.read64 (c.request.base + 0#64) = _ at cm
    change (framed c.cpu).mem.read64 (c.request.base + 16#64) = _ at cn
    simp only [BitVec.add_zero] at cm
    rw [show (framed c.cpu).readReg64 .x1 = c.request.base from c.requestAddress, cm, cn]
    rfl
  · intro p held
    have wm : c.args.work (c.cpu.readReg64 .x2) ∈ exclusive c.args
        (c.cpu.readReg64 .x0) (c.cpu.readReg64 .x2) (frame c.cpu) := by simp [exclusive]
    have outside : ¬(c.args.work (c.cpu.readReg64 .x2)).Contains p := by
      obtain ⟨r, rm, present⟩ := held
      exact fun hit => c.geometry.readWrite _ wm _ rm p ⟨hit, present⟩
    have far := caller_outside_delta _ (c.geometry.valid _ (List.mem_append_right _ wm)) p outside
    change workExtent _ _ ≤ (p - c.cpu.readReg64 .x2).toNat at far
    unfold workExtent inputExtent at far
    rw [memory]
    refine (writeWords_outside _ _ _ _ _ ?_).trans (metadata_shared c p held)
    rw [Crypto.HMACSHA256.copy_offset_distance p (c.cpu.readReg64 .x2) 24 (by omega)]
    omega
  · rw [memory]
    have written := prefix_written ready.mem (c.cpu.readReg64 .x2 + 24#64)
      (BitVec.ofNat 64 c.args.commitments.size) (BitVec.ofNat 64 c.args.entries.size)
    simpa only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt mFit, Nat.mod_eq_of_lt nFit] using written

end Crypto.Kzg.CellChallenge.ARM64
