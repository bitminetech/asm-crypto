import Proofs.BlsPsi.X86ADXConjugateStage
import Proofs.BlsPsi.SelectionValue

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 savedReg platformState)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2 (readCoordinate)
open Crypto.BlsPsi.ARM64 (constantValue constant_reduced conjugate_reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)

def OutsideFrame {base : Val} (c : Invocation base) (s : Cpu) : Prop :=
  ∀ p, ¬(frame c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p

theorem constant_value {base : Val} {c : Invocation base} {s : Cpu} (stable : OutsideFrame c s) (y : Bool) :
    readCoordinate (byteView s.mem) (multiplierSlice base y).base = constantValue y := by
  let w := mul_windows c y
  have prior : readCoordinate (byteView c.cpu.mem) (multiplierSlice base y).base = constantValue y := by
    cases y
    · change readCoordinate (byteView c.cpu.mem) ((multipliersArea base).base+0#64) = xMultiplier
      rw [BitVec.add_zero]; exact c.xMultiplierValue
    · exact c.yMultiplierValue
  refine (coordinate_agree w.left (fun p h => ?_)).trans prior
  apply congrArg (fun b => some (none,b))
  exact stable p (fun clash => c.separated p (.inr clash) (.inr (.inl (.inl (w.leftIn p h)))))

theorem multiply_call_outside {base : Val} {c : Invocation base} {s : Cpu} (y : Bool)
    (live : s.ms = none) (sp : s.regs.get .rsp = c.cpu.regs.get .rsp-344#64) (p : Val)
    (outside : ¬(callSlot c.cpu).Contains p) :
    (multiplyCPU base y s).mem.read p = s.mem.read p := by
  let mid := execute (multiplySetup y) s
  have shape := multiply_setup y s live
  have stack : mid.regs.get .rsp-8#64 = (callSlot c.cpu).base := by
    dsimp only [mid]
    rw [shape]
    simp (config := {decide := true}) only [Regs.get_set_ne,sp,callSlot_start]
  have mem : mid.mem = s.mem := by dsimp only [mid]; rw [shape]
  change (mid.mem.writeSize .q (mid.regs.get .rsp-8#64) ((mulSite y).resume base)).read p = _
  rw [stack,mem]
  exact Crypto.HMACSHA256.X86_64.store64_outside _ _ _ p (caller_outside_delta _ (callSlot_valid c) _ outside)

private theorem coefficient_canonical (m : Mem) (p : Val) (r : BlsFp6Mul.reduced (readCoordinate (byteView m) p)) :
    (Mul.readCoefficients m p).canonical := r

structure CoordinateResult {base : Val} (c : Invocation base) (y : Bool) (s t : Cpu) : Prop where
  pc : t.rip = base+BitVec.ofNat 64 (if y then 425 else 284)
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp-344#64
  live : t.ms = none
  code : ∀ i : Image, loaded i.bytes (i.address c.cpu base) t
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  value : readCoordinate (byteView t.mem) (workCoordinate c.cpu y).base =
    BlsFp6Mul.product (constantValue y) (conjugate (readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base))
  outside : ∀ p, ¬(workCoordinate c.cpu y).Contains p → ¬(temporary c.cpu).Contains p →
    ¬(multiplyStack c.cpu).Contains p → ¬(callSlot c.cpu).Contains p → t.mem.read p = s.mem.read p

structure CoordinateExecution {base : Val} (c : Invocation base) (y : Bool) (s t : Cpu)
    (negEvents mulEvents : List Event) : Prop where
  conjugateEntry : ConjugateEntry c y s
  negate : Neg.Replay BlsFpNeg.StandardImage.x86Instructions (Child.negX.base base) c.authority (negChild base y s)
    Neg.program negEvents (negated (negChild base y s))
  multiplyPrelude : LinkedReplay (wrapper base) c.authority (negated (negChild base y s))
    (multiplyTrace y (negated (negChild base y s))) (multiplyCPU base y (negated (negChild base y s)))
  multiplyGeometry : MulPlaced c y (multiplyCPU base y (negated (negChild base y s)))
  multiplyCall : ∃ inner : Mul.Invocation (Child.mulX.base base),
    inner.cpu = multiplyCPU base y (negated (negChild base y s)) ∧
      Mul.CallObservation inner.cpu inner.authority mulEvents
  multiplier : Mul.Path (multiplyCPU base y (negated (negChild base y s))) c.authority
    (multiplyCPU base y (negated (negChild base y s))) mulEvents t
  result : CoordinateResult c y s t

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem coordinate_serial {base : Val} {c : Invocation base} {s : Cpu} {y : Bool}
    (ready : ConjugateReady c y s) (pool : s.regs.get .r12 = (multipliersArea base).base)
    (stable : OutsideFrame c s) :
    ∃ out negEvents mulEvents, CoordinateExecution c y s out negEvents mulEvents := by
  let e : ConjugateEntry c y s := conjugate_entry ready
  let n := negChild base y s
  let mid := negated n
  let child := multiplyCPU base y mid
  have a : NegCall (Child.negX.base base) c.authority n := e.admitted
  obtain ⟨negEvents,negPath⟩ := Neg.path a.pc a.code a.live a.grants a.wx
  have conj : Conjugated c y s mid := conjugation_result ready e
  have multiplier : mid.regs.get .r12 = (multipliersArea base).base := (conj.saved 2).trans pool
  obtain ⟨pre,g⟩ := multiply_dispatch y conj.pc conj.live conj.sp multiplier conj.code
  let w := mul_windows c y
  have tempIn (p : Val) (h : (temporary c.cpu).Contains p) : (frame c.cpu).Contains p := w.rightIn p h
  have midStable : OutsideFrame c mid := by
    intro p away
    have h := conj.outside p (fun q => away (tempIn p q)) (fun q => away (callSlot_inside c p q))
    exact (Crypto.ARM64.Imported.read8_of_cell p h).trans (stable p away)
  have childStable : OutsideFrame c child := by
    intro p away
    exact (multiply_call_outside y conj.live conj.sp p (fun h => away (callSlot_inside c p h))).trans (midStable p away)
  have right : readCoordinate (byteView child.mem) (temporary c.cpu).base =
      conjugate (readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base) := by
    refine (coordinate_agree w.right (fun p h => ?_)).trans conj.value
    apply congrArg (fun b => some (none,b))
    exact multiply_call_outside y conj.live conj.sp p (fun clash =>
      callSlot_temporary c p ⟨clash,regionSlice_inside _ _ _ (scratch_valid c) (by change 192+96 ≤ 288; decide) p h⟩)
  have factor := constant_value childStable y
  have knownValues : MultiplyValues c child := by
    refine ⟨?_,?_,?_,?_⟩
    · rw [show Mul.leftRegion child = _ from g.left]
      exact coefficient_canonical _ _ (factor.symm ▸ constant_reduced y)
    · rw [show Mul.rightRegion child = _ from g.right]
      exact coefficient_canonical _ _ (right.symm ▸ conjugate_reduced _ ready.reduced)
    · intro op
      have agree : readWords (byteView child.mem) (mulPool base c.cpu op).base =
          readWords (byteView c.cpu.mem) (mulPool base c.cpu op).base := by
        apply read_field_agree
        · have valid := c.mulPoolValid op
          have room : 48 ≤ (mulPool base c.cpu op).bytes := by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)
          change (mulPool base c.cpu op).base.toNat + (mulPool base c.cpu op).bytes ≤ 2^64 at valid
          change (mulPool base c.cpu op).base.toNat + 48 ≤ 2^64
          omega
        · intro p h
          apply congrArg (fun b => some (none,b))
          apply childStable
          intro clash
          have room : 48 ≤ (mulPool base c.cpu op).bytes := by cases op <;> first | exact Nat.le_refl 48 | exact (by decide : 48 ≤ 56)
          have inPool : (mulPool base c.cpu op).Contains p :=
            ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left room _)⟩
          exact c.separated p (.inr clash) (.inr (.inl (.inr (.inr (.inl ⟨op,inPool⟩)))))
      exact agree.trans ((Crypto.BlsFp2Inverse.X86_64.limbs_view _ _).symm.trans (c.mulModulus op))
    · rw [byteView_read64,← c.mulInverse,byteView_read64]
      apply read64_eq_of_cells _
      intro i
      apply congrArg (fun b => some (none,b))
      apply childStable
      intro clash
      have constant : (mulPool base c.cpu .multiply).Contains ((mulPool base c.cpu .multiply).base+48#64+BitVec.ofNat 64 i.val) := by
        rw [BitVec.add_assoc,← show BitVec.ofNat 64 48 = 48#64 from rfl,← BitVec.ofNat_add]
        exact caller_region_contains_offset _ (c.mulPoolValid .multiply) _ (by change 48 + i.val < 56; have := i.isLt; omega)
      exact c.separated _ (.inr clash) (.inr (.inl (.inr (.inr (.inl ⟨.multiply,constant⟩)))))
  let inner := multiply_inputs c g knownValues
  obtain ⟨mulEvents,mulPath,mulResult,observed⟩ := Mul.full_execution inner
  obtain ⟨underParent,m⟩ := multiply_result g knownValues mulPath mulResult
  have value := m.value
  rw [factor,right] at value
  have saved (i : Fin 6) : (Mul.complete child).regs.get (savedReg i) = s.regs.get (savedReg i) := by
    have register : child.regs.get (savedReg i) = mid.regs.get (savedReg i) := by
      change (((execute (multiplySetup y) mid).regs).set .rsp _).get _ = _
      rw [Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide),multiply_setup y mid conj.live]
      rw [Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide),Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide),
        Regs.get_set_ne _ _ _ _ (by fin_cases i <;> decide)]
    exact (m.saved i).trans (register.trans (conj.saved i))
  refine ⟨Mul.complete child,negEvents,mulEvents,
    ⟨e,negPath,pre,g,⟨inner,rfl,observed⟩,underParent,
      ⟨m.pc.trans (by cases y <;> rfl),m.sp,m.live,m.loaded,saved,value,?_⟩⟩⟩
  intro p out tmp spill slot
  exact (m.frame p out spill).trans ((multiply_call_outside y conj.live conj.sp p slot).trans
    (Crypto.ARM64.Imported.read8_of_cell p (conj.outside p tmp slot)))

end Crypto.BlsPsi.X86_64.ADX
