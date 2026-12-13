import Proofs.BlsG2Compress.RISCVOutput

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access memoryEvent)
open Crypto.AES128CTR.RISCV64 (observations observations_length)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

local notation "AffineRun" => Crypto.BlsG2Affine.RISCV64.Native
local notation "SignLinked" => Crypto.BlsFp2SignBit.RISCV64.StandardCall.LinkedRun
local notation "ByteEvents" => Crypto.BlsFpToBytes.RISCV64.StandardCall.events

inductive Native {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | wrapper {s t : CPU} {events} (ctx : Context c s)
      (path : Replay riscvInstructions base s events t) : Native c s events t
  | affine {t : CPU} {events}
      (path : AffineRun (affineInvocation c) (affineEntry c.cpu) events t) : Native c (affineEntry c.cpu) events t
  | bytes {entry p q r s out : CPU} {a b d e f} {child : Crypto.BlsFpToBytes.RISCV64.StandardCall.Invocation (Callee.toHigh.base base)}
      (start : Context c entry) (path : BytesNative child entry a b d e f p q r s out) :
      Native c entry (ByteEvents a b d e f) out
  | sign {s t : CPU} {events} (ctx : Context c s)
      (path : SignLinked (Callee.signBit.base base) s events t) : Native c s events t
  | append {s t u : CPU} {first rest} (a : Native c s first t) (b : Native c t rest u) :
      Native c s (first ++ rest) u

theorem ByteRun.native {base : Addr} {c : Invocation base} {i : Coefficient} {s t : CPU} {enterEvents byteEvents}
    (walk : ByteRun c i s t enterEvents byteEvents) (ctx : Context c s) :
    Native c s (enterEvents ++ byteEvents) t := by
  obtain ⟨a,b,d,e,f,p,q,r,u,rfl,child,checked⟩ := walk.replay
  exact (Native.wrapper ctx walk.enter).append (Native.bytes (ctx.advance walk.enter) checked)

theorem SignRun.native {base : Addr} {c : Invocation base} {s t : CPU} {enterEvents signEvents}
    (walk : SignRun c s t enterEvents signEvents) (ctx : Context c s) :
    Native c s (enterEvents ++ signEvents) t :=
  (Native.wrapper ctx walk.enter).append (Native.sign (ctx.advance walk.enter) walk.run)

def frontEvents (s : CPU) := headEvents s ++ observations Callee.affine.segment (headEnd s)

theorem front_native {base : Addr} (c : Invocation base) :
    Native c c.cpu (frontEvents c.cpu) (affineEntry c.cpu) := by
  have ctx := context_initial c
  have head := head_replay c
  exact .wrapper ctx (replay_append head (call_replay .affine (head_cursor c) (ctx.advance head)))

theorem front_public {base : Addr} (a b : Invocation base) (same : SamePublic a.cpu b.cpu) :
    frontEvents a.cpu = frontEvents b.cpu := by
  unfold frontEvents
  rw [head_public a b same, call_public .affine ((head_cursor a).pc.trans (head_cursor b).pc.symm)]

def instructionBound : Nat := capture.length + scanStart.length + (scanCode 12).length + mark.length +
  Callee.affine.segment.length + Crypto.BlsG2Affine.RISCV64.instructionBound +
  Callee.toHigh.segment.length + Callee.toLow.segment.length + 2 * Crypto.BlsFpToBytes.RISCV64.StandardCall.stepBound +
  Callee.signBit.segment.length + Crypto.BlsFp2SignBit.RISCV64.StandardCall.stepBound + emit.length + finish.length

set_option maxRecDepth 21000 in
set_option maxHeartbeats 7200000 in
theorem complete_pair {base : Addr} (a b : Invocation base) (pub : SamePublic a.cpu b.cpu) :
    ∃ s t events, events.length ≤ instructionBound ∧ Native a a.cpu events s ∧ Native b b.cpu events t ∧
      Result a s ∧ Result b t := by
  obtain ⟨p,q,aff,affBound,affA,affB,firstA,firstB,ctxA,ctxB⟩ := affine_pair a b pub
  obtain ⟨pH,qH,pL,qL,high,low,highA,highB,lowA,lowB⟩ := through_bytes a b pub firstA firstB ctxA ctxB
  have ya := lowA.facts.keeps_y.trans highA.facts.keeps_y
  have yb := lowB.facts.keeps_y.trans highB.facts.keeps_y
  have la := affine_encoding firstA
  have rb := affine_encoding firstB
  obtain ⟨s,t,sign,signA,signB⟩ := sign_pair a b pub lowA.facts.cursor lowB.facts.cursor lowA.context lowB.context
    (by rw [ya]; exact la.2.1) (by rw [yb]; exact rb.2.1)
    (by rw [ya]; exact la.2.2.2.2) (by rw [yb]; exact rb.2.2.2.2)
  have bodyA := body_result a firstA highA.facts lowA.facts signA.facts
  have bodyB := body_result b firstB highB.facts lowB.facts signB.facts
  obtain ⟨endA, resultA⟩ := serial_tail a bodyA signA.finalContext
  obtain ⟨endB, resultB⟩ := serial_tail b bodyB signB.finalContext
  have left := (((((front_native a).append (.affine affA)).append (highA.native ctxA)).append
    (lowA.native highA.context)).append (signA.native lowA.context)).append (.wrapper signA.finalContext endA)
  have right := (((((front_native b).append (.affine affB)).append (highB.native ctxB)).append
    (lowB.native highB.context)).append (signB.native lowB.context)).append (.wrapper signB.finalContext endB)
  rw [← front_public a b pub,
    ← call_public .toHigh (firstA.cursor.pc.trans firstB.cursor.pc.symm),
    ← call_public .toLow (highA.facts.cursor.pc.trans highB.facts.cursor.pc.symm),
    ← call_public .signBit (lowA.facts.cursor.pc.trans lowB.facts.cursor.pc.symm),
    ← tail_public pub bodyA bodyB] at right
  have hiBound := highA.count
  have loBound := lowA.count
  have signBound := signA.bound
  refine ⟨_,_,_,?_,left,right,resultA,resultB⟩
  simp only [instructionBound, frontEvents, headEvents, tailEvents, List.length_append, observations_length]
  omega

end Crypto.BlsG2Compress.RISCV64
