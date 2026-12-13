import Proofs.BlsPsi2.RISCVAmbient

namespace Crypto.BlsPsi2.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access BorrowAgreement MemorySchedule)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (Replay SailRun CheckedSailImage)
open Crypto.BlsFp6Mul.RISCV64 (view)
open Crypto.BlsG2Affine.RISCV64 (SailPath)

set_option maxRecDepth 20000
set_option maxHeartbeats 6500000

inductive Native {base : Addr} (c : Invocation base) : CPU → List (List Access) → CPU → Prop where
  | nil (s : CPU) : Native c s [] s
  | segment {s t events} (i : Image) (path : Replay i.bytes (i.address c.cpu base) s events t)
      (ctx : Context c s) (cert : CheckedSailImage i.bytes) : Native c s events t
  | affine {t events}
      (path : Crypto.BlsG2Affine.RISCV64.Native (affineCall c) (affineCPU c.cpu) events t) :
      Native c (affineCPU c.cpu) events t
  | append {s t u first rest} (head : Native c s first t) (tail : Native c t rest u) :
      Native c s (first ++ rest) u

private theorem scale_path {base : Addr} {c : Invocation base} {anchor s t : CPU}
    {events : List (List Access)} (path : Crypto.BlsFp2MulFpStandard.RISCV64.Path anchor s events t)
    (eq : anchor.pc = Child.scale.base base) (ctx : Context c s) : Native c s events t := by
  induction path with
  | nil => exact .nil _
  | segment image first _ ih =>
    rw [scale_image_address (origin := c.cpu) eq image] at first
    exact .append (.segment (.scale image) first ctx image.verified) (ih (ctx.advance first))

private theorem negate_path {base : Addr} {c : Invocation base} {anchor s t : CPU}
    {events : List (List Access)} (path : Crypto.BlsFp2NegStandard.RISCV64.Path anchor s events t)
    (eq : anchor.pc = Child.negate.base base) (ctx : Context c s) : Native c s events t := by
  induction path with
  | nil => exact .nil _
  | segment image first _ ih =>
    rw [neg_image_address (origin := c.cpu) eq image] at first
    exact .append (.segment (.negate image) first ctx image.verified) (ih (ctx.advance first))

attribute [local irreducible] affineCPU selectedCPU normalizedCPU negInput negOutput normalizedInput scaleCPU
  finalCPU affineTrace scaleTrace scaleEvents selectedTrace negateTrace negEvents normalizationTrace in
theorem full_native {base : Addr} {c : Invocation base} {a u : CPU} {events}
    (path : AffineNative (affineCall c) (affineCPU c.cpu) events a)
    (r : AffineResult (affineCall c) a) (o : Outer c a u) :
    Native c c.cpu (fullTrace c.cpu a u events) (finalCPU u) := by
  have initial := Native.segment .wrapper (through_affine_setup c) (Context.initial c) wrapper_sail
  have affine := Native.affine path
  have scaleSetup := Native.segment .wrapper o.scalePrep (affine_context path r) wrapper_sail
  have scale := scale_path o.scale.circuit o.scaleEntry.pc o.scaleEntry.ctx
  have x := Native.segment .wrapper o.selectX o.chooseX.ctx wrapper_sail
  have negSetup := Native.segment .wrapper o.negPrep (o.chooseX.ctx.advance o.selectX) wrapper_sail
  have neg := negate_path o.neg.run o.negEntry.pc o.negEntry.ctx
  have y := Native.segment .wrapper o.selectY o.chooseY.ctx wrapper_sail
  have normal := Native.segment .wrapper o.normal o.beforeNormal.ctx wrapper_sail
  have leave := Native.segment .wrapper o.finish (o.beforeNormal.ctx.advance o.normal) wrapper_sail
  have run := initial.append (affine.append (scaleSetup.append (scale.append (x.append
    (negSetup.append (neg.append (y.append (normal.append leave))))))))
  simpa only [fullTrace, List.append_assoc] using run

theorem Native.retire {base : Addr} {c : Caller base} {s t serial current : CPU} {events}
    (run : Native (clip c) s events t) (env : c.Environment) (tick : Nat)
    (seen : s = view (scope base c.cpu) serial)
    (agree : BorrowAgreement (scope base c.cpu).protected serial current)
    {m : Machine} (board : ScalarBoard m) (state : StateAgrees m current) :
    ∃ final out physical, SailPath env.schedule (affineInverseBase base c.cpu) tick m current events final out ∧
      Retirement c serial t events m physical out final := by
  induction run generalizing tick m serial current with
  | nil =>
    exact ⟨m, current, serial, .segment (.nil _ _ _),
      ⟨.nil _, seen, fun _ _ => rfl, state, fun _ _ => rfl, agree⟩⟩
  | segment i path ctx cert =>
    obtain ⟨final, out, physical, walked, evidence⟩ := segment_actual i path cert ctx env tick seen agree board state
    exact ⟨final, out, physical, .segment walked, evidence⟩
  | affine path =>
    obtain ⟨physical, final, out, raw, clipped, frame, sail, agrees, stable, related⟩ :=
      Crypto.BlsG2Affine.RISCV64.Ambient.scheduled_full path env.schedule tick env.ram seen agree board state
    have address : Crypto.BlsG2Affine.RISCV64.inverseBase (affineCall (clip c)).cpu =
        affineInverseBase base c.cpu :=
      affine_base_agrees (affine_entry (clip c))
    rw [address] at sail
    exact ⟨final, out, physical, sail, ⟨.affine (affine_entry (clip c)).pc raw, clipped, frame, agrees, stable, related⟩⟩
  | @append s t u first rest _ _ front back =>
    obtain ⟨mid, out, physical, f, left⟩ := front tick seen agree board state
    obtain ⟨final, result, endState, g, right⟩ :=
      back (tick+first.length) left.clipped left.related (board.of_system left.stable) left.agrees
    exact ⟨final, result, endState, .append f g, left.append right⟩

end Crypto.BlsPsi2.RISCV64
