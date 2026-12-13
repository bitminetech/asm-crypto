import Proofs.BlsG2Compress.RISCVThroughBytes

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (observations)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp6Mul.RISCV64 (view_register)

local notation "SignPath" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.Path
local notation "SignEvents" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.events
local notation "SignPublic" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.SamePublic
local notation "SignLinked" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.LinkedRun
local notation "SignScope" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.scope

def signOf (origin : CPU) : BitVec 64 :=
  BitVec.ofNat 64 (EthLib.Cryptography.Bls.Fp2.signBit
    (Crypto.BlsG2Affine.decode (point origin)).toAffine.2).toNat

theorem sign_call_context {base : Addr} {c : Invocation base} {s : CPU}
    (cur : Cursor base c.cpu s 92) (ctx : Context c s) : Context c (signEntry s) :=
  ctx.advance (call_replay .signBit cur ctx)

theorem sign_entry_y (s : CPU) (p : Addr) {base : Addr} (pc : s.pc = base + 92#64) :
    readCoordinate (signEntry s) p = readCoordinate s p := by
  unfold readCoordinate
  rw [show (signEntry s).mem = s.mem from (enter_effect .signBit base s pc).memory]

theorem sign_public {base : Addr} {a b : Invocation base} {s t : CPU} (pub : SamePublic a.cpu b.cpu)
    (curA : Cursor base a.cpu s 92) (curB : Cursor base b.cpu t 92)
    (ctxA : Context a (signEntry s)) (ctxB : Context b (signEntry t))
    (canA : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate (signEntry s) (affineY a.cpu).base))
    (canB : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate (signEntry t) (affineY b.cpu).base)) :
    SignPublic (signInvocation (sign_geometry a curA) ctxA canA)
      (signInvocation (sign_geometry b curB) ctxB canB) := by
  have left := sign_geometry a curA
  have right := sign_geometry b curB
  unfold Crypto.BlsFp2SignBit.RISCV64.StandardCall.SamePublic
  rw [signInvocation_cpu, signInvocation_cpu]
  have sp := left.sp.trans ((congrArg (· - 320#64) pub.stack).trans right.sp.symm)
  have src : (affineY a.cpu).base = (affineY b.cpu).base := by rw [affine_y_eq, affine_y_eq, pub.stack]
  have dst : (signArea a.cpu).base = (signArea b.cpu).base := by rw [sign_area_eq, sign_area_eq, pub.stack]
  exact ⟨sp, (congrArg Region.base left.input).trans (src.trans (congrArg Region.base right.input).symm),
    (congrArg Region.base left.output).trans (dst.trans (congrArg Region.base right.output).symm),
    left.returnAddress.trans right.returnAddress.symm⟩

structure SignRun {base : Addr} (c : Invocation base) (before out : CPU)
    (enterEvents signEvents : List (List Access)) : Prop where
  enter : Replay riscvInstructions base before enterEvents (signEntry before)
  run : SignLinked (Callee.signBit.base base) (signEntry before) signEvents out
  bound : signEvents.length ≤ Crypto.BlsFp2SignBit.RISCV64.StandardCall.stepBound
  facts : SignResult c before out
  finalContext : Context c out

set_option maxRecDepth 21000 in
set_option maxHeartbeats 6000000 in
theorem sign_pair {base : Addr} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu) {s t : CPU}
    (curA : Cursor base a.cpu s 92) (curB : Cursor base b.cpu t 92) (ctxA : Context a s) (ctxB : Context b t)
    (canA : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate s (affineY a.cpu).base))
    (canB : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate t (affineY b.cpu).base))
    (refA : Crypto.BlsFp2SignBit.reference (readCoordinate s (affineY a.cpu).base).c0
      (readCoordinate s (affineY a.cpu).base).c1 = signOf a.cpu)
    (refB : Crypto.BlsFp2SignBit.reference (readCoordinate t (affineY b.cpu).base).c0
      (readCoordinate t (affineY b.cpu).base).c1 = signOf b.cpu) :
    ∃ outA outB events, SignRun a s outA (observations Callee.signBit.segment s) events ∧
      SignRun b t outB (observations Callee.signBit.segment t) events := by
  have goneA := sign_call_context curA ctxA
  have goneB := sign_call_context curB ctxB
  have reducedA : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate (signEntry s) (affineY a.cpu).base) :=
    (sign_entry_y s _ curA.pc).symm ▸ canA
  have reducedB : Crypto.BlsG2Neg.ValidCoordinate (readCoordinate (signEntry t) (affineY b.cpu).base) :=
    (sign_entry_y t _ curB.pc).symm ▸ canB
  let left := signInvocation (sign_geometry a curA) goneA reducedA
  let right := signInvocation (sign_geometry b curB) goneB reducedB
  obtain ⟨midA, tailA, a₀, a₁, a₂, a₃, a₄, a₅, pathA⟩ := Crypto.BlsFp2SignBit.RISCV64.StandardCall.native_path left
  obtain ⟨midB, tailB, b₀, b₁, b₂, b₃, b₄, b₅, pathB⟩ := Crypto.BlsFp2SignBit.RISCV64.StandardCall.native_path right
  have same := Crypto.BlsFp2SignBit.RISCV64.StandardCall.public_trace
    (sign_public pub curA curB goneA goneB reducedA reducedB) pathA pathB
  obtain ⟨outA, exactA, outViewA, keptA⟩ := restore_sign pathA.replay
    (signInvocation_cpu (sign_geometry a curA) goneA reducedA)
  obtain ⟨outB, exactB, outViewB, keptB⟩ := restore_sign pathB.replay
    (signInvocation_cpu (sign_geometry b curB) goneB reducedB)
  have afterA := sign_result a curA goneA reducedA refA pathA outViewA keptA
  have afterB := sign_result b curB goneB reducedB refB pathB outViewB keptB
  have last := exactB
  rw [← same] at last
  exact ⟨outA, outB, _, ⟨call_replay .signBit curA ctxA, exactA, pathA.length_le, afterA, Crypto.BlsG2Compress.RISCV64.SignRun.context exactA goneA⟩,
    ⟨call_replay .signBit curB ctxB, last, pathA.length_le, afterB, Crypto.BlsG2Compress.RISCV64.SignRun.context exactB goneB⟩⟩

end Crypto.BlsG2Compress.RISCV64
