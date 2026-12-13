import Proofs.BlsG2Affine.X86Inverse

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view lift_authority)
open Crypto.BlsFp12Conjugate (words_agree slice_valid slice_inside)

structure ChildResult {base : Val} (c : Invocation base) (s t : Cpu) (site : Site)
    (trace : List Event) : Prop where
  path : Path c.cpu c.authority s trace t
  context : Context c.cpu t
  step : Step (read (layout c.cpu)) site s.mem t.mem
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.output.area (layout c.cpu)).Contains p →
    ¬(site.destination.area (layout c.cpu)).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp) + BitVec.ofNat 64 (afterBytes site)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  kept : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

theorem read_agree {l : Layout} (valid : l.Valid) {s t : Cpu} {a : Operand}
    (same : ∀ p, (a.area l).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a := by
  let low := Crypto.BlsFp12Conjugate.slice (a.area l) 0 48
  let upper := Crypto.BlsFp12Conjugate.slice (a.area l) 48 48
  have lowWords : readLimbs t.mem (a.address l) = readLimbs s.mem (a.address l) := by
    rw [limbs_view, limbs_view]
    have sameBounds : (⟨a.address l, 48⟩ : Region) = low := by
      change Region.mk _ _ = Region.mk (_ + 0#64) _
      rw [BitVec.add_zero]
      rfl
    apply words_agree _ _
    · rw [sameBounds]
      exact slice_valid _ _ _ (a.valid valid) (by change 0 + 48 ≤ 96; decide) (by decide)
    · intro p held
      rw [sameBounds] at held
      exact same p (slice_inside _ _ _ (a.valid valid) (by change 0 + 48 ≤ 96; decide) (by decide) p held)
  have highWords : readLimbs t.mem (a.address l + 48#64) = readLimbs s.mem (a.address l + 48#64) := by
    rw [limbs_view, limbs_view]
    have sameBounds : (⟨a.address l + 48#64, 48⟩ : Region) = upper := rfl
    apply words_agree _ _
    · rw [sameBounds]
      exact slice_valid _ _ _ (a.valid valid) (by change 48 + 48 ≤ 96; decide) (by decide)
    · intro p held
      rw [sameBounds] at held
      exact same p (slice_inside _ _ _ (a.valid valid) (by change 48 + 48 ≤ 96; decide) (by decide) p held)
  rw [read, read, lowWords, highWords]

theorem preserved_read {l : Layout} (valid : l.Valid) {s t : Cpu} {a output : Operand}
    (separated : output ≠ a)
    (frame : ∀ p, ¬l.child.Contains p → ¬(output.area l).Contains p →
      (byteView t.mem).cells p = (byteView s.mem).cells p) :
    read l t.mem a = read l s.mem a :=
  read_agree valid (fun p held =>
    frame p (a.outsideChild valid held) (fun hit => Operand.disjoint valid separated p ⟨hit, held⟩))

private theorem narrowed_pair {a b : Val} (one : a = b) (s : Quadratic.Invocation accelerated a) (t : Quadratic.Invocation accelerated b)
    (same : Crypto.BlsFp2Inverse.X86_64.Public s.cpu t.cpu) :
    ∃ x y trace, trace.length ≤ Crypto.BlsFp2Inverse.X86_64.instructionBound accelerated ∧
      LinkedReplay (Crypto.BlsFp2Inverse.X86_64.family accelerated a) s.authority s.cpu trace x ∧
      LinkedReplay (Crypto.BlsFp2Inverse.X86_64.family accelerated b) t.authority t.cpu trace y ∧
      Crypto.BlsFp2Inverse.X86_64.SerialResult s x ∧ Crypto.BlsFp2Inverse.X86_64.SerialResult t y := by
  cases one
  exact Crypto.BlsFp2Inverse.X86_64.paired s t same

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7000000 in
private theorem inverse_result {base : Val} (c : Invocation base) {s t : Cpu} {off : Nat} {trace : List Event}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c.cpu s)
    (member : (inverseSite, off) ∈ stages)
    (ready : reduced (read (layout c.cpu) s.mem (.input 2)))
    (path : LinkedReplay (Crypto.BlsFp2Inverse.X86_64.family accelerated (inverseBase c.cpu))
      (inverseAuthority c s) s trace t)
    (result : Crypto.BlsFp2Inverse.X86_64.SerialResult (inverse_invocation c entry ctx member ready) t) :
    ChildResult c s t inverseSite trace := by
  let l := layout c.cpu
  let src := Operand.input 2
  let dst := Operand.temporary 0
  have x0 := entry.arg0 src rfl
  have x1 := entry.arg1 dst rfl
  have outside (p : Val) (awayChild : ¬l.child.Contains p) (awayOut : ¬(dst.area l).Contains p) :
      (byteView t.mem).cells p = (byteView s.mem).cells p := by
    apply congrArg (fun value => some (none, value))
    apply result.frame
    · exact fun held => awayChild (frame_child c entry p held)
    · intro held
      change (⟨s.regs.get .rsi, 96⟩ : Region).Contains p at held
      rw [x1] at held
      exact awayOut held
  have after := ctx.advance (c := c) (fun p offScope => outside p
    (fun stack => offScope (.inr (child_inside c p stack)))
    (fun writes => offScope (output_exclusive c (.temporary 0) (by decide) p writes)))
  have broaden : LinkedReplay (Crypto.BlsFp2Inverse.X86_64.family accelerated (inverseBase c.cpu)) c.authority s trace t :=
    lift_authority path
  have wrap : Path c.cpu c.authority s trace t := by
    simpa only [List.append_nil] using Path.inverse broaden (.nil _)
  have val : read l t.mem dst = inverseSite.operation.evaluate (read l s.mem) := by
    have numeric := result.value
    change (Crypto.BlsFp2Square.X86_64.readCoefficients t.mem (s.regs.get .rsi)).values =
      Crypto.BlsFp2Inverse.reference (Crypto.BlsFp2Square.X86_64.readCoefficients s.mem (s.regs.get .rdi)).bytes at numeric
    rw [x0, x1] at numeric
    have values (mem : Mem) (op : Operand) :
        (Crypto.BlsFp2Square.X86_64.readCoefficients mem (op.address l)).values = read l mem op := by
      unfold Crypto.BlsFp2Square.X86_64.readCoefficients Crypto.BlsFp2Add.Coefficients.values read
      dsimp only
      rw [limbs_view, limbs_view]
    have canonical : (Crypto.BlsFp2Square.X86_64.readCoefficients s.mem (src.address l)).canonical := by
      change reduced (Crypto.BlsFp2Square.X86_64.readCoefficients s.mem (src.address l)).values
      have eq := values s.mem src
      exact (congrArg reduced eq).symm ▸ ready
    have inversion : invert (Crypto.BlsFp2Square.X86_64.readCoefficients s.mem (src.address l)).values =
        Crypto.BlsFp2Inverse.reference (Crypto.BlsFp2Square.X86_64.readCoefficients s.mem (src.address l)).bytes :=
      Crypto.BlsFp6Inverse.invert_agrees _ canonical
    rw [values, ← inversion, values] at numeric
    exact numeric
  refine ⟨wrap, after, ⟨val, val, ?_⟩, (fun p nc no _ => outside p nc no),
    (by simpa only [show afterBytes inverseSite = 0 by rfl, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using result.returns), result.stack, result.saved, result.live⟩
  intro op apart _
  exact preserved_read (valid_layout c) apart.symm outside

set_option maxRecDepth 18000 in
theorem inverse_pair {base : Val} (c d : Invocation base) {s t : Cpu} {off : Nat}
    (left : Entered c.cpu s inverseSite off) (right : Entered d.cpu t inverseSite off)
    (ctxL : Context c.cpu s) (ctxR : Context d.cpu t) (member : (inverseSite, off) ∈ stages)
    (canonL : reduced (read (layout c.cpu) s.mem (.input 2)))
    (canonR : reduced (read (layout d.cpu) t.mem (.input 2)))
    (pc : c.cpu.rip = d.cpu.rip) (sameLayout : layout c.cpu = layout d.cpu) :
    ∃ outL outR trace, trace.length ≤ Crypto.BlsFp2Inverse.X86_64.instructionBound accelerated ∧
      ChildResult c s outL inverseSite trace ∧ ChildResult d t outR inverseSite trace := by
  let invL := inverse_invocation c left ctxL member canonL
  let invR := inverse_invocation d right ctxR member canonR
  have sameBase : inverseBase c.cpu = inverseBase d.cpu := by
    unfold inverseBase anchor
    rw [pc]
  have same : Crypto.BlsFp2Inverse.X86_64.Public s t := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [left.arg0 (.input 2) rfl, right.arg0 (.input 2) rfl, sameLayout]
    · rw [left.arg1 (.temporary 0) rfl, right.arg1 (.temporary 0) rfl, sameLayout]
    · rw [left.sp, right.sp, sameLayout]
    · rw [left.continuation, right.continuation, pc]
  obtain ⟨x, y, events, bound, replayL, replayR, resultL, resultR⟩ :=
    narrowed_pair sameBase invL invR same
  exact ⟨x, y, events, bound,
    inverse_result c left ctxL member canonL replayL resultL,
    inverse_result d right ctxR member canonR replayR resultR⟩

end Crypto.BlsG2Affine.X86_64
