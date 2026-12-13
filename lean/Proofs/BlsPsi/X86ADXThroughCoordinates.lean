import Proofs.BlsPsi.X86ADXCoordinatePublic
import Proofs.BlsPsi.X86ADXNative
import Proofs.BlsPsi.X86ADXNormalizedCandidate
import Proofs.BlsPsi.X86ADXFinite

namespace Crypto.BlsPsi.X86_64.ADX

local instance : Crypto.BlsG2Affine.X86_64.FeatureProfile := ⟨true⟩

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsPsi2 (readCoordinate readPoint finiteMask)
open Crypto.BlsPsi.ARM64 (affineTarget candidateTarget affine_reduced)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.HMACSHA256 (regionSlice_inside regionSlices_disjoint)

def originalPoint (s : Cpu) := readPoint (byteView s.mem) (pointArea s).base

private theorem affine_coordinates_at {base : Val} {c : Invocation base} {s : Cpu}
    (a : Crypto.BlsG2Affine.X86_64.Invocation (Child.affine.base base))
    (cpu : a.cpu = affineCPU base c.cpu) (r : Crypto.BlsG2Affine.X86_64.SerialResult a s) :
    ∀ y, readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base = affineTarget y (originalPoint c.cpu) := by
  have e : AffineEntry c (affineCPU base c.cpu) := affine_entry c
  have eq := r.value
  rw [cpu,affine_input_value e] at eq
  have order (y : Bool) : (workCoordinate c.cpu y).base =
    (affineScratch c.cpu).base+coordinateOffset y := by
    rw [affine_scratch_shape,workCoordinate,scratch_shape]
    cases y <;> rfl
  have given : (readCoordinate (byteView s.mem) ((affineScratch c.cpu).base+0#64),
      readCoordinate (byteView s.mem) ((affineScratch c.cpu).base+96#64)) =
      BlsG2Affine.reference (originalPoint c.cpu) := by
    have located := e.output
    have representation (m : Mem) (p : Val) :
        ((Crypto.BlsFpMul.X86_64.readLimbs m p).value,(Crypto.BlsFpMul.X86_64.readLimbs m (p+48#64)).value) =
          readCoordinate (byteView m) p := by
      rw [Crypto.BlsFp2Inverse.X86_64.limbs_view,Crypto.BlsFp2Inverse.X86_64.limbs_view]
      rfl
    have affineRep (origin : Cpu) (i : Fin 2) :
        Crypto.BlsG2Affine.X86_64.read (Crypto.BlsG2Affine.X86_64.layout origin) s.mem (.output i) =
        readCoordinate (byteView s.mem) (origin.regs.get .rsi+BitVec.ofNat 64 (96 * i.val)) := by
      exact representation _ _
    unfold Crypto.BlsG2Affine.X86_64.outputValue at eq
    rw [affineRep,affineRep,located] at eq
    exact eq
  intro y
  rw [order]
  cases y
  · exact congrArg Prod.fst given
  · exact congrArg Prod.snd given

theorem coordinate_native {base : Val} {c : Invocation base} {y : Bool} {s t : Cpu} {neg mul}
    (run : CoordinateExecution c y s t neg mul) :
    Native c s (coordinateTrace base y s neg mul) t := by
  let e := run.conjugateEntry
  simpa only [coordinateTrace,List.append_assoc] using
    Native.append (.wrapper e.copy) (.append (.wrapper e.dispatch)
      (.append (.negate run.negate) (.append (.wrapper run.multiplyPrelude) (.multiply run.multiplyGeometry run.multiplier))))

structure ThroughCoordinates {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  ready : BeforeNormalize c s (finite c.cpu)
  coefficients : ∀ y, readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base = candidateTarget y (originalPoint c.cpu)
  outside : OutsideFrame c s
  keptSaved : ∀ p, (saved c.cpu).Contains p → s.mem.read p = (capturedCPU c.cpu).mem.read p

structure CoordinateRun {base : Val} (c : Invocation base) (a s : Cpu) (events : List Event) : Prop where
  path : Native c a events s
  result : ThroughCoordinates c s
  start : ConjugateReady c false (multipliersReady a)
  middle : ∃ m xNeg xMul yNeg yMul,
    CoordinateExecution c false (multipliersReady a) m xNeg xMul ∧
    ConjugateReady c true m ∧ CoordinateExecution c true m s yNeg yMul ∧
    events = localTrace [multiplierAddress] a ++ coordinateTrace base false (multipliersReady a) xNeg xMul ++
      coordinateTrace base true m yNeg yMul

private theorem work_disjoint {base : Val} (c : Invocation base) :
    (workCoordinate c.cpu false).Disjoint (workCoordinate c.cpu true) :=
  regionSlices_disjoint _ _ _ _ _ (scratch_valid c) (by decide) (by change 96+96 ≤ 288; decide)

private theorem negate_pool_value {base : Val} {c : Invocation base} {s : Cpu} (stable : OutsideFrame c s) :
    readWords (byteView s.mem) (negatePool base).base = BlsFpNeg.modulusWords := by
  have qq : readWords (byteView s.mem) (negatePool base).base =
      readWords (byteView c.cpu.mem) (negatePool base).base := by
    apply read_field_agree _ c.negatePoolValid
    intro p held
    apply congrArg (fun b => some (none,b))
    exact stable p (fun clash => c.separated p (.inr clash) (.inr (.inl (.inr (.inr (.inr (.inl held)))))))
  exact qq.trans ((Crypto.BlsFp2Inverse.X86_64.limbs_view _ _).symm.trans c.negateModulus)

set_option maxRecDepth 18000 in
set_option maxHeartbeats 14000000 in
theorem through_coordinates {base : Val} {c : Invocation base} {a : Cpu}
    (serial : Crypto.BlsG2Affine.X86_64.SerialResult (affineCall c) a) :
    ∃ out events, CoordinateRun c a out events := by
  let s := multipliersReady a
  let entry := affine_entry c
  let started := affine_returned serial
  have aff := affine_coordinates_at (c := c) (affineCall c) rfl serial
  have setup := multipliers_replay started
  have args : s = _ := multipliers_form a started.live
  have next : s.rip = a.rip+7#64 := congrArg Cpu.rip args
  have pc : s.rip = base+149#64 := next.trans (by rw [started.pc,BitVec.add_assoc]; rfl)
  have keeps (r : GPR) (apart : .r12 ≠ r) : s.regs.get r = a.regs.get r := by
    rw [args,Regs.get_set_ne _ _ _ _ apart]
  have sp := (keeps .rsp (by decide)).trans started.sp
  have live : s.ms = none := (congrArg Cpu.ms args).trans started.live
  have sm : s.mem = a.mem := by rw [args]
  have factor : s.regs.get .r12 = (multipliersArea base).base := multipliers_register started
  have coordinates (y : Bool) : readCoordinate (byteView s.mem) (workCoordinate c.cpu y).base =
      affineTarget y (originalPoint c.cpu) := by rw [sm]; exact aff y
  have stableStart : OutsideFrame c s := by
    intro p away
    rw [sm]
    exact (affine_preserves serial p (fun h => away (affine_spill_inside c p h))
      (fun h => away (scratch_inside c p h))).trans (entry.unchanged p away)
  have xReady : ConjugateReady c false s :=
    ⟨pc,sp,live,(coordinates false).symm ▸ affine_reduced _ false,negate_pool_value stableStart,
      fun i => setup.keeps_code (c.rights i) (started.code i)⟩
  obtain ⟨mid,nX,mX,x⟩ := coordinate_serial xReady factor stableStart
  let xDone := x.result
  have stepOutside {y : Bool} {u v : Cpu} (e : CoordinateResult c y u v) (p : Val)
      (h : ¬(frame c.cpu).Contains p) : v.mem.read p = u.mem.read p :=
    e.outside p (fun q => h ((mul_windows c y).targetIn p q)) (fun q => h ((mul_windows c y).rightIn p q))
      (fun q => h ((mul_windows c y).stackIn p q)) (fun q => h (callSlot_inside c p q))
  have midStable : OutsideFrame c mid := fun p h => (stepOutside xDone p h).trans (stableStart p h)
  have yValue : readCoordinate (byteView mid.mem) (workCoordinate c.cpu true).base =
      affineTarget true (originalPoint c.cpu) := by
    refine (coordinate_agree (mul_windows c true).target (fun p h => ?_)).trans (coordinates true)
    apply congrArg (fun b => some (none,b))
    exact xDone.outside p (fun q => work_disjoint c p ⟨q,h⟩)
      (fun q => (mul_windows c true).targetRight p ⟨h,q⟩)
      (fun q => (mul_windows c true).stackTarget p ⟨q,h⟩)
      (fun q => (mul_windows c true).targetLink p ⟨h,q⟩)
  have yReady : ConjugateReady c true mid := ⟨xDone.pc,xDone.sp,xDone.live,
    yValue.symm ▸ affine_reduced _ true,negate_pool_value midStable,xDone.code⟩
  obtain ⟨out,nY,mY,y⟩ := coordinate_serial yReady ((xDone.saved 2).trans factor) midStable
  let yDone := y.result
  have regs (i : Fin 6) : out.regs.get (savedReg i) = s.regs.get (savedReg i) :=
    (yDone.saved i).trans (xDone.saved i)
  have mask : s.regs.get .r13 = finiteMask (finite c.cpu) :=
    (keeps .r13 (by decide)).trans (started.mask.trans (entry.mask.trans (congrArg finiteMask (finite_scan c))))
  have keepSavedByte (p : Val) (held : (saved c.cpu).Contains p) :
      out.mem.read p = (capturedCPU c.cpu).mem.read p := by
    have retained {y : Bool} {u v : Cpu} (e : CoordinateResult c y u v) :=
      e.outside p
        (fun q => (show (scratch c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p
            ⟨regionSlice_inside _ _ _ (scratch_valid c) (by change (if y then 96 else 0)+96 ≤ 288; cases y <;> decide) p q,held⟩)
        (fun q => (show (scratch c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p
            ⟨regionSlice_inside _ _ _ (scratch_valid c) (by change 192+96 ≤ 288; decide) p q,held⟩)
        (fun q => (show (multiplyStack c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p ⟨q,held⟩)
        (fun q => (show (callSlot c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p ⟨q,held⟩)
    have before := affine_preserves serial p
      (fun q => (show (affineFrame c.cpu).Disjoint (saved c.cpu) from
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p ⟨q,held⟩)
      (fun q => (show (affineScratch c.cpu).Disjoint (saved c.cpu) from
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p ⟨q,held⟩)
    have noSlot : ¬(callSlot c.cpu).Contains p := fun q =>
      (show (callSlot c.cpu).Disjoint (saved c.cpu) from
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)) p ⟨q,held⟩
    exact (retained yDone).trans ((retained xDone).trans ((congrArg (fun m : Mem => m.read p) sm).trans
      (before.trans (entry.outsideCall p noSlot))))
  have final : ThroughCoordinates c out := by
    refine ⟨⟨yDone.pc,yDone.sp,(regs 0).trans ((keeps .rbx (by decide)).trans started.result),
      (regs 1).trans ((keeps .rbp (by decide)).trans started.point),(regs 3).trans mask,yDone.live,yDone.code⟩,?_ ,
      fun p h => (stepOutside yDone p h).trans (midStable p h),keepSavedByte⟩
    intro axis
    cases axis
    · have result := xDone.value
      rw [coordinates false] at result
      refine (coordinate_agree (mul_windows c false).target (fun p h => ?_)).trans result
      apply congrArg (fun b => some (none,b))
      exact yDone.outside p (fun q => work_disjoint c p ⟨h,q⟩)
        (fun q => (mul_windows c false).targetRight p ⟨h,q⟩)
        (fun q => (mul_windows c false).stackTarget p ⟨q,h⟩)
        (fun q => (mul_windows c false).targetLink p ⟨h,q⟩)
    · have result := yDone.value
      rw [yValue] at result
      exact result
  let trace := localTrace [multiplierAddress] a ++ coordinateTrace base false s nX mX ++ coordinateTrace base true mid nY mY
  have path : Native c a trace out := by
    simpa only [trace,List.append_assoc] using
      Native.append (.wrapper setup) (.append (coordinate_native x) (coordinate_native y))
  exact ⟨out,trace,⟨path,final,xReady,⟨mid,nX,mX,nY,mY,x,yReady,y,rfl⟩⟩⟩

end Crypto.BlsPsi.X86_64.ADX
