import Proofs.BlsG1Compress.RISCVAfterAffine
import Proofs.BlsG1Compress.RISCVToBytesReplay
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

local notation "ByteScope" => Crypto.BlsFpToBytes.RISCV64.StandardCall.scope
local notation "ByteEvents" => Crypto.BlsFpToBytes.RISCV64.StandardCall.events

def affineWords (origin out : CPU) :=
  ((readLimbs out.mem (affineX origin).base).bytes, (readLimbs out.mem (affineY origin).base).bytes)

theorem affine_encoding {base : Addr} {origin s : CPU} (pointFacts : AfterAffine base origin s) :
    let p := Crypto.BlsG1Affine.decode (point origin)
    Crypto.BlsFpNeg.Valid (affineWords origin s).1 ∧ Crypto.BlsFpNeg.Valid (affineWords origin s).2 ∧
    Crypto.BlsFpToBytes.reference (affineWords origin s).1 = (fieldBytes p.toAffine.1).toList ∧
    Crypto.BlsFpSignBit.reference (affineWords origin s).2 =
      BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp.signBit p.toAffine.2).toNat := by
  apply affine_words
  simpa only [affineWords, ofLE_words] using pointFacts.pointValue

structure AfterBytes (base : Addr) (origin prev out : CPU) : Prop where
  cursor : Cursor base origin out 82
  mask : out.reg 19#5 = (headEnd origin).reg 19#5
  encoding : (readLimbs out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  y : readLimbs out.mem (affineY origin).base = readLimbs prev.mem (affineY origin).base
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = (affineEntry origin).reg r
  unchanged : ∀ p, ¬(output origin).Contains p → ¬(leafStack origin).Contains p → out.mem.cells p = prev.mem.cells p

private theorem x_is_canonical {base : Addr} {origin s : CPU} (facts : AfterAffine base origin s) :
    (readLimbs s.mem (affineX origin).base).value < Crypto.BlsFpNeg.modulus := by
  have reduced := (affine_encoding facts).1
  simpa only [Crypto.BlsFpNeg.Valid, affineWords, ofLE_words] using reduced

theorem outer_call_fixed (child : Callee) (s : CPU) (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) :
    (entered child s).reg r = s.reg r := by
  have holds : ∀ (child : Callee) (r : Reg), r ∈ ([3#5, 4#5] : List Reg) →
      ∀ op ∈ child.segment, op.registerTarget ≠ some r := by
    intro child
    cases child <;> decide +kernel
  rw [← actual_call]
  exact Crypto.AES128CTR.RISCV64.run_keeps_register child.segment s r (holds child r fixed)

theorem bytes_call_context {base : Addr} {c : Invocation base} {s : CPU} (aff : AfterAffine base c.cpu s)
    (ctx : Context c s) : Context c (bytesEntry s) :=
  ctx.advance (call_replay .toBytes aff.cursor ctx)

noncomputable abbrev bytesChild {base : Addr} {c : Invocation base} {s : CPU} (aff : AfterAffine base c.cpu s) (ctx : Context c s) :=
  toBytesInvocation (bytes_entered aff.cursor (x_is_canonical aff)) (bytes_call_context aff ctx)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem bytes_result {base : Addr} (c : Invocation base) {prev p q r s out : CPU} {a b d e f : List (List Access)}
    (aff : AfterAffine base c.cpu prev) (ctx : Context c prev)
    (run : BytesNative (bytesChild aff ctx) (bytesEntry prev) a b d e f p q r s out) :
    AfterBytes base c.cpu prev out := by
  let child := bytesChild aff ctx
  have entry := bytes_entered aff.cursor (x_is_canonical aff)
  have project := toBytesInvocation_cpu entry (bytes_call_context aff ctx)
  have call := enter_effect .toBytes base prev aff.cursor.pc
  obtain ⟨ret, sp, saved, fixed⟩ := run.control project
  have val := run.value project
  rw [entry.input, entry.output, show (bytesEntry prev).mem = prev.mem from call.memory] at val
  have preserves (addr : Addr) (awayResult : ¬(output c.cpu).Contains addr)
      (awayStack : ¬(leafStack c.cpu).Contains addr) : out.mem.cells addr = prev.mem.cells addr := by
    have noWrite : ¬(ByteScope (Callee.toBytes.base base) (bytesEntry prev)).exclusive addr := by
      intro hit
      change (Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion (bytesEntry prev)).Contains addr ∨
        (Crypto.BlsFpToBytes.RISCV64.StandardCall.stackRegion (bytesEntry prev)).Contains addr at hit
      rw [entry.output, entry.frame] at hit
      exact hit.elim awayResult awayStack
    exact (run.frame addr noWrite).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells addr) call.memory)
  refine ⟨⟨ret.trans entry.link, sp.trans entry.stack, ?_, ?_⟩, ?_, val.trans (affine_encoding aff).2.2.1,
    ?_, ?_, preserves⟩
  · exact (saved 2).trans (call.input.trans aff.cursor.input)
  · exact (saved 3).trans (call.output.trans aff.cursor.output)
  · exact (saved 4).trans (call.mask.trans aff.mask)
  · apply Crypto.BlsFp2Mul.read_field_agree _ (regionSlice_valid _ 1424 48 (frame_valid c)
      (by change 1424 + 48 ≤ 1600; decide))
    intro addr inside
    apply preserves addr
    · exact fun overlap => c.stackOutput addr ⟨regionSlice_inside _ 1424 48 (frame_valid c)
        (by change 1424 + 48 ≤ 1600; decide) addr inside, overlap⟩
    · exact fun overlap => regionSlices_disjoint _ 976 400 1424 48 (frame_valid c) (by decide)
        (by change 1424 + 48 ≤ 1600; decide) addr ⟨overlap, inside⟩
  · intro reg seen
    exact (fixed reg seen).trans ((outer_call_fixed .toBytes prev reg seen).trans (aff.fixed reg seen))

theorem bytes_public {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {p q : CPU} (affA : AfterAffine base a.cpu p) (affB : AfterAffine base b.cpu q)
    (ctxA : Context a p) (ctxB : Context b q) : Crypto.BlsFpToBytes.RISCV64.StandardCall.SamePublic
      (bytesChild affA ctxA) (bytesChild affB ctxB) := by
  let left := bytes_entered affA.cursor (x_is_canonical affA)
  let right := bytes_entered affB.cursor (x_is_canonical affB)
  rw [Crypto.BlsFpToBytes.RISCV64.StandardCall.SamePublic, toBytesInvocation_cpu left (bytes_call_context affA ctxA),
    toBytesInvocation_cpu right (bytes_call_context affB ctxB)]
  change (bytesEntry p).reg 2#5 = (bytesEntry q).reg 2#5 ∧
    (Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion (bytesEntry p)).base =
      (Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion (bytesEntry q)).base ∧
    (Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion (bytesEntry p)).base =
      (Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion (bytesEntry q)).base ∧ (bytesEntry p).reg 1#5 = (bytesEntry q).reg 1#5
  refine ⟨?_, ?_, ?_, left.link.trans right.link.symm⟩
  · rw [left.stack, right.stack, same.stack]
  · rw [left.input, right.input, affine_x_eq, affine_x_eq, same.stack]
  · rw [left.output, right.output, same.output]

end Crypto.BlsG1Compress.RISCV64
