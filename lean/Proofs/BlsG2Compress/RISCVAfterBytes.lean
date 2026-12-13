import Proofs.BlsG2Compress.RISCVAfterAffine
import Proofs.BlsG2Compress.RISCVToBytesReplay
import Proofs.AES128CTR.RISCV64RegisterFrame

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)

local notation "ByteScope" => Crypto.BlsFpToBytes.RISCV64.StandardCall.scope

def Coefficient.encoding (i : Coefficient) (origin : CPU) : List UInt8 :=
  let x := (Crypto.BlsG2Affine.decode (point origin)).toAffine.1
  (fieldBytes (match i with
    | .high => x.c1
    | .low => x.c0)).toList

def affineWords (origin s : CPU) : Crypto.BlsFp2Add.Element × Crypto.BlsFp2Add.Element :=
  (readCoordinate s (affineArea origin).base, readCoordinate s (affineY origin).base)

theorem affine_encoding {base : Addr} {origin s : CPU} (affine : AfterAffine base origin s) :
    let (x, y) := affineWords origin s
    let p := Crypto.BlsG2Affine.decode (point origin)
    Crypto.BlsG2Neg.ValidCoordinate x ∧ Crypto.BlsG2Neg.ValidCoordinate y ∧
      Crypto.BlsFpToBytes.reference x.c1 = Coefficient.high.encoding origin ∧
      Crypto.BlsFpToBytes.reference x.c0 = Coefficient.low.encoding origin ∧
      Crypto.BlsFp2SignBit.reference y.c0 y.c1 =
        BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit p.toAffine.2).toNat := by
  apply affine_components
  simpa only [affineWords, readCoordinate, Crypto.BlsFp6MulV.representative,
    ofLE_words, coordinateValue] using affine.pointValue

structure AfterBytes (i : Coefficient) (base : Addr) (origin prev out : CPU) : Prop where
  cursor : Cursor base origin out (i.child.offset + 4)
  mask : out.reg 19#5 = prev.reg 19#5
  encoding : (readLimbs out.mem (i.destination origin).base).bytes.toList = i.encoding origin
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = prev.reg r
  unchanged : ∀ p, ¬(i.destination origin).Contains p → ¬(leafStack origin).Contains p →
    out.mem.cells p = prev.mem.cells p

theorem outer_call_fixed (child : Callee) (s : CPU) (r : Reg) (fixed : r ∈ ([3#5, 4#5] : List Reg)) :
    (entered child s).reg r = s.reg r := by
  have holds : ∀ (child : Callee) (r : Reg), r ∈ ([3#5, 4#5] : List Reg) →
      ∀ op ∈ child.segment, op.registerTarget ≠ some r := by
    intro child
    cases child <;> decide +kernel
  rw [← actual_call]
  exact Crypto.AES128CTR.RISCV64.run_keeps_register child.segment s r (holds child r fixed)

theorem bytes_call_context {base : Addr} {c : Invocation base} {s : CPU} (i : Coefficient)
    (cursor : Cursor base c.cpu s (i.child.offset - i.child.argumentBytes))
    (ctx : Context c s) : Context c (bytesEntry i s) :=
  ctx.advance (call_replay i.child cursor ctx)

noncomputable abbrev bytesChild {base : Addr} {c : Invocation base} {s : CPU} (i : Coefficient)
    (cursor : Cursor base c.cpu s (i.child.offset - i.child.argumentBytes))
    (ctx : Context c s) (reduced : (readLimbs s.mem (i.source c.cpu).base).value < Crypto.BlsFpNeg.modulus) :=
  toBytesInvocation (bytes_entered i cursor reduced) (bytes_call_context i cursor ctx)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem bytes_result {base : Addr} (i : Coefficient) (c : Invocation base) {prev p q r s out : CPU}
    {a b d e f : List (List Access)}
    (cursor : Cursor base c.cpu prev (i.child.offset - i.child.argumentBytes)) (ctx : Context c prev)
    (canonical : (readLimbs prev.mem (i.source c.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (matchBytes : Crypto.BlsFpToBytes.reference (readLimbs prev.mem (i.source c.cpu).base).bytes = i.encoding c.cpu)
    (run : BytesNative (bytesChild i cursor ctx canonical) (bytesEntry i prev) a b d e f p q r s out) :
    AfterBytes i base c.cpu prev out := by
  have entry := bytes_entered i cursor canonical
  have project := toBytesInvocation_cpu entry (bytes_call_context i cursor ctx)
  have call := enter_effect i.child base prev cursor.pc
  obtain ⟨ret, sp, saved, fixed⟩ := run.control project
  have val := run.value project
  rw [entry.input, entry.output, show (bytesEntry i prev).mem = prev.mem from call.memory] at val
  have preserves (addr : Addr) (awayResult : ¬(i.destination c.cpu).Contains addr)
      (awayStack : ¬(leafStack c.cpu).Contains addr) : out.mem.cells addr = prev.mem.cells addr := by
    have noWrite : ¬(ByteScope (Callee.toHigh.base base) (bytesEntry i prev)).exclusive addr := by
      intro hit
      change (Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion (bytesEntry i prev)).Contains addr ∨
        (Crypto.BlsFpToBytes.RISCV64.StandardCall.stackRegion (bytesEntry i prev)).Contains addr at hit
      rw [entry.output, entry.frame] at hit
      exact hit.elim awayResult awayStack
    exact (run.frame addr noWrite).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells addr) call.memory)
  refine ⟨⟨ret.trans entry.link, sp.trans entry.stack, ?_, ?_⟩, ?_, val.trans matchBytes, ?_, preserves⟩
  · exact (saved 2).trans (call.input.trans cursor.input)
  · exact (saved 3).trans (call.output.trans cursor.output)
  · exact (saved 4).trans call.mask
  · intro reg seen
    exact (fixed reg seen).trans (outer_call_fixed i.child prev reg seen)

theorem bytes_public {base : Addr} (i : Coefficient) {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {p q : CPU} (leftCursor : Cursor base a.cpu p (i.child.offset - i.child.argumentBytes))
    (rightCursor : Cursor base b.cpu q (i.child.offset - i.child.argumentBytes)) (ctxA : Context a p) (ctxB : Context b q)
    (reducedA : (readLimbs p.mem (i.source a.cpu).base).value < Crypto.BlsFpNeg.modulus)
    (reducedB : (readLimbs q.mem (i.source b.cpu).base).value < Crypto.BlsFpNeg.modulus) :
    Crypto.BlsFpToBytes.RISCV64.StandardCall.SamePublic (bytesChild i leftCursor ctxA reducedA)
      (bytesChild i rightCursor ctxB reducedB) := by
  let left := bytes_entered i leftCursor reducedA
  let right := bytes_entered i rightCursor reducedB
  have l := enter_effect i.child base p leftCursor.pc
  have r := enter_effect i.child base q rightCursor.pc
  have sp : p.reg 2#5 = q.reg 2#5 := by rw [leftCursor.stack, rightCursor.stack, same.stack]
  have output : p.reg 18#5 = q.reg 18#5 := by rw [leftCursor.output, rightCursor.output, same.output]
  rw [Crypto.BlsFpToBytes.RISCV64.StandardCall.SamePublic, toBytesInvocation_cpu left (bytes_call_context i leftCursor ctxA),
    toBytesInvocation_cpu right (bytes_call_context i rightCursor ctxB)]
  simpa only [Crypto.BlsFpToBytes.RISCV64.StandardCall.inputRegion, Crypto.BlsFpToBytes.RISCV64.StandardCall.outputRegion,
    Crypto.BlsFp6Mul.RISCV64.view_register] using (show
      (bytesEntry i p).reg 2#5 = (bytesEntry i q).reg 2#5 ∧
      (bytesEntry i p).reg 10#5 = (bytesEntry i q).reg 10#5 ∧
      (bytesEntry i p).reg 11#5 = (bytesEntry i q).reg 11#5 ∧
      (bytesEntry i p).reg 1#5 = (bytesEntry i q).reg 1#5 from by
    refine ⟨left.stack.trans (same.stack ▸ right.stack.symm), ?_, ?_, left.link.trans right.link.symm⟩
    · change (entered i.child p).reg 10#5 = (entered i.child q).reg 10#5
      rw [l.first, r.first]
      cases i <;> simp [Coefficient.child, Callee.first, sp]
    · change (entered i.child p).reg 11#5 = (entered i.child q).reg 11#5
      rw [l.second, r.second]
      cases i <;> simp [Coefficient.child, Callee.second, output])

end Crypto.BlsG2Compress.RISCV64
