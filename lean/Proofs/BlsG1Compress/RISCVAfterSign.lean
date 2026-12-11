import Proofs.BlsG1Compress.RISCVAfterBytes
import Proofs.BlsG1Compress.RISCVSignBitReplay

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

local notation "SignScope" => Crypto.BlsFpSignBit.RISCV64.StandardCall.scope

structure AfterSign (base : Addr) (origin prev out : CPU) : Prop where
  cursor : Cursor base origin out 90
  mask : out.reg 19#5 = (headEnd origin).reg 19#5
  encoding : (readLimbs out.mem (output origin).base).bytes.toList =
    (fieldBytes (Crypto.BlsG1Affine.decode (point origin)).toAffine.1).toList
  sign : out.mem.read64 (signArea origin).base =
    BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp.signBit (Crypto.BlsG1Affine.decode (point origin)).toAffine.2).toNat
  fixed : ∀ r ∈ ([3#5, 4#5] : List Reg), out.reg r = (affineEntry origin).reg r
  unchanged : ∀ p, ¬(signArea origin).Contains p → ¬(leafStack origin).Contains p → out.mem.cells p = prev.mem.cells p

private theorem y_is_canonical {base : Addr} {origin aff s : CPU} (first : AfterAffine base origin aff)
    (front : AfterBytes base origin aff s) : (readLimbs s.mem (affineY origin).base).value < Crypto.BlsFpNeg.modulus := by
  rw [front.y]
  have reduced := (affine_encoding first).2.1
  simpa only [Crypto.BlsFpNeg.Valid, affineWords, ofLE_words] using reduced

theorem sign_call_context {base : Addr} {c : Invocation base} {aff s : CPU} (front : AfterBytes base c.cpu aff s)
    (ctx : Context c s) : Context c (signEntry s) :=
  ctx.advance (call_replay .signBit front.cursor ctx)

noncomputable abbrev signChild {base : Addr} {c : Invocation base} {aff s : CPU} (first : AfterAffine base c.cpu aff)
    (front : AfterBytes base c.cpu aff s) (ctx : Context c s) :=
  signInvocation (sign_entered front.cursor (y_is_canonical first front)) (sign_call_context front ctx)

theorem signChild_project {base : Addr} {c : Invocation base} {aff s : CPU} (first : AfterAffine base c.cpu aff)
    (front : AfterBytes base c.cpu aff s) (ctx : Context c s) : (signChild first front ctx).cpu =
    Crypto.BlsFp6Mul.RISCV64.view (SignScope (Callee.signBit.base base) (signEntry s)) (signEntry s) :=
  signInvocation_cpu _ _

set_option maxRecDepth 16000 in
set_option maxHeartbeats 5000000 in
theorem sign_result {base : Addr} (c : Invocation base) {aff prev p q r s out : CPU} {a b d e f : List (List Access)}
    (first : AfterAffine base c.cpu aff) (front : AfterBytes base c.cpu aff prev) (ctx : Context c prev)
    (run : SignNative (signChild first front ctx) (signEntry prev) a b d e f p q r s out) :
    AfterSign base c.cpu prev out := by
  have entry := sign_entered front.cursor (y_is_canonical first front)
  have project := signChild_project first front ctx
  have call := enter_effect .signBit base prev front.cursor.pc
  obtain ⟨ret, sp, saved, fixed⟩ := run.control project
  have val := run.value project
  rw [entry.input, entry.output, show (signEntry prev).mem = prev.mem from call.memory, front.y] at val
  have preserves (addr : Addr) (awayResult : ¬(signArea c.cpu).Contains addr)
      (awayStack : ¬(leafStack c.cpu).Contains addr) : out.mem.cells addr = prev.mem.cells addr := by
    have noWrite : ¬(SignScope (Callee.signBit.base base) (signEntry prev)).exclusive addr := by
      intro hit
      change (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion (signEntry prev)).Contains addr ∨
        (Crypto.BlsFpSignBit.RISCV64.StandardCall.stackRegion (signEntry prev)).Contains addr at hit
      rw [entry.output, entry.frame] at hit
      exact hit.elim awayResult awayStack
    exact (run.frame addr noWrite).trans (congrArg (fun m : Crypto.RISCV64.Memory => m.cells addr) call.memory)
  refine ⟨⟨ret.trans entry.link, sp.trans entry.stack, ?_, ?_⟩, ?_, ?_, val.trans (affine_encoding first).2.2.2,
    ?_, preserves⟩
  · exact (saved 2).trans (call.input.trans front.cursor.input)
  · exact (saved 3).trans (call.output.trans front.cursor.output)
  · exact (saved 4).trans (call.mask.trans front.mask)
  · have kept : readLimbs out.mem (output c.cpu).base = readLimbs prev.mem (output c.cpu).base := by
      apply Crypto.BlsFp2Mul.read_field_agree _ c.outputWindow.extent
      intro addr inside
      apply preserves addr
      · exact fun overlap => c.stackOutput addr ⟨regionSlice_inside _ 1472 8 (frame_valid c)
          (by change 1472 + 8 ≤ 1600; decide) addr overlap, inside⟩
      · exact fun overlap => c.stackOutput addr ⟨leaf_stack_inside c addr overlap, inside⟩
    rw [kept, front.encoding]
  · intro reg seen
    exact (fixed reg seen).trans ((outer_call_fixed .signBit prev reg seen).trans (front.fixed reg seen))

theorem sign_public {base : Addr} {a b : Invocation base} (same : SamePublic a.cpu b.cpu)
    {affA affB p q : CPU} (firstA : AfterAffine base a.cpu affA) (firstB : AfterAffine base b.cpu affB)
    (frontA : AfterBytes base a.cpu affA p) (frontB : AfterBytes base b.cpu affB q)
    (ctxA : Context a p) (ctxB : Context b q) : Crypto.BlsFpSignBit.RISCV64.StandardCall.SamePublic
      (signChild firstA frontA ctxA) (signChild firstB frontB ctxB) := by
  let left := sign_entered frontA.cursor (y_is_canonical firstA frontA)
  let right := sign_entered frontB.cursor (y_is_canonical firstB frontB)
  rw [Crypto.BlsFpSignBit.RISCV64.StandardCall.SamePublic, signChild_project firstA frontA ctxA, signChild_project firstB frontB ctxB]
  change (signEntry p).reg 2#5 = (signEntry q).reg 2#5 ∧
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion (signEntry p)).base =
      (Crypto.BlsFpSignBit.RISCV64.StandardCall.inputRegion (signEntry q)).base ∧
    (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion (signEntry p)).base =
      (Crypto.BlsFpSignBit.RISCV64.StandardCall.outputRegion (signEntry q)).base ∧ (signEntry p).reg 1#5 = (signEntry q).reg 1#5
  refine ⟨?_, ?_, ?_, left.link.trans right.link.symm⟩
  · rw [left.stack, right.stack, same.stack]
  · rw [left.input, right.input, affine_y_eq, affine_y_eq, same.stack]
  · rw [left.output, right.output, sign_area_eq, sign_area_eq, same.stack]

end Crypto.BlsG1Compress.RISCV64
