import Proofs.BlsPsi.RISCVCoordinatePublic
import Proofs.BlsPsi.RISCVNative
import Proofs.BlsPsi.RISCVPlatform
import Proofs.BlsPsi.SelectionValue

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.BlsPsi2 (finiteMask readCoordinate readPoint)
open Crypto.BlsPsi.ARM64 (affineTarget candidateTarget affine_reduced)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)

def originalPoint (s : CPU) := readPoint s.mem (pointArea s).base
def multiplierStart (s : CPU) := runDecoded multiplierSetup s

private theorem affine_coordinates_at {base : Addr} {c : Invocation base} {s : CPU}
    (a : Crypto.BlsG2Affine.RISCV64.Invocation (Child.affine.base base))
    (cpu : a.cpu = affineCPU c.cpu) (r : Crypto.BlsG2Affine.RISCV64.SerialResult a s) :
    ∀ y, readCoordinate s.mem (workCoordinate c.cpu y).base = affineTarget y (originalPoint c.cpu) := by
  have e : AffineEntry c (affineCPU c.cpu) := affine_entry c
  have eq := r.value
  rw [cpu,affine_input_value e] at eq
  have order (y : Bool) : (workCoordinate c.cpu y).base =
    (affineScratch c.cpu).base+coordinateOffset y := by
    cases y
    · change (frame c.cpu).base+1648#64 = (frame c.cpu).base+1648#64+0#64
      rw [BitVec.add_zero]
    · change (frame c.cpu).base+1744#64 = (frame c.cpu).base+1648#64+96#64
      rw [BitVec.add_assoc]; rfl
  have given : (readCoordinate s.mem ((affineScratch c.cpu).base+0#64),
      readCoordinate s.mem ((affineScratch c.cpu).base+96#64)) =
      BlsG2Affine.reference (originalPoint c.cpu) := by
    have located := e.output
    unfold Crypto.BlsG2Affine.RISCV64.outputValue at eq
    change (readCoordinate s.mem ((affineCPU c.cpu).reg 11+0#64),
      readCoordinate s.mem ((affineCPU c.cpu).reg 11+96#64)) = _ at eq
    rw [located] at eq
    exact eq
  intro y
  rw [order]
  cases y
  · exact congrArg Prod.fst given
  · exact congrArg Prod.snd given

theorem coordinate_native {base : Addr} {c : Invocation base} {y : Bool} {s t : CPU} {neg mul}
    (ready : ConjugateReady c y s) (run : CoordinateExecution c y s t neg mul) :
    Native c s (coordinateTrace y s neg mul) t := by
  let e := run.letEntry
  have b := ready.ctx.advance e.copy
  have d := (conjugation_result ready e run.negate).ctx
  simpa only [coordinateTrace,List.append_assoc] using
    Native.append (.wrapper ready.ctx e.copy) (.append (.wrapper b e.dispatch)
      (.append (.negate e.ctx run.negate) (.append (.wrapper d run.multiplyPrelude) (.multiply run.multiplier))))

structure ThroughCoordinates {base : Addr} (c : Invocation base) (s : CPU) : Prop where
  pc : s.pc = base+172#64
  sp : s.reg 2 = c.cpu.reg 2-400#64
  point : s.reg 18 = c.cpu.reg 10
  out : s.reg 9 = c.cpu.reg 11
  mask : s.reg 20 = finiteMask (finite c.cpu)
  platform : s.reg 3 = c.cpu.reg 3 ∧ s.reg 4 = c.cpu.reg 4
  coefficients : ∀ y, readCoordinate s.mem (workCoordinate c.cpu y).base = candidateTarget y (originalPoint c.cpu)
  outside : ∀ p, ¬(frame c.cpu).Contains p → s.mem.cells p = c.cpu.mem.cells p
  keptSaved : ∀ p, (saved c.cpu).Contains p → s.mem.cells p = (affineCPU c.cpu).mem.cells p
  context : Context c s

private theorem work_disjoint {base : Addr} (c : Invocation base) :
    (workCoordinate c.cpu false).Disjoint (workCoordinate c.cpu true) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1744+96 ≤ 2048; decide)

private theorem affine_keeps_platform {base : Addr} {c : Invocation base} {s : CPU}
    (r : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) s) :
    s.reg 3 = c.cpu.reg 3 ∧ s.reg 4 = c.cpu.reg 4 := by
  have safe (reg : Reg) (inList : reg = 3 ∨ reg = 4) :
      (affineCPU c.cpu).reg reg = c.cpu.reg reg := by
    exact wrapper_platform (through_affine_setup c) (Context.initial c) reg inList
  exact ⟨(r.regs 3 (by decide)).trans (safe 3 (.inl rfl)),(r.regs 4 (by decide)).trans (safe 4 (.inr rfl))⟩

structure CoordinateRun {base : Addr} (c : Invocation base) (a s : CPU) (events : List (List Access)) : Prop where
  path : Native c a events s
  result : ThroughCoordinates c s
  start : ConjugateReady c false (multiplierStart a)
  middle : ∃ m xNeg xMul yNeg yMul,
    CoordinateExecution c false (multiplierStart a) m xNeg xMul ∧
    ConjugateReady c true m ∧ CoordinateExecution c true m s yNeg yMul ∧
    events = observations multiplierSetup a ++ coordinateTrace false (multiplierStart a) xNeg xMul ++
      coordinateTrace true m yNeg yMul

set_option maxRecDepth 18000 in
set_option maxHeartbeats 12000000 in
theorem through_coordinates {base : Addr} {c : Invocation base} {a : CPU}
    (started : AffineReturned c a)
    (serial : Crypto.BlsG2Affine.RISCV64.SerialResult (affineCall c) a) :
    ∃ out events, CoordinateRun c a out events := by
  let s := multiplierStart a
  have aff := affine_coordinates_at (c := c) (affineCall c) rfl serial
  have setup := multiplier_setup_replay started.ctx started.pc
  have ctx := started.ctx.advance setup
  have args := multiplier_form a
  have pc : s.pc = base+80#64 := args.2.1.trans (by rw [started.pc,BitVec.add_assoc]; rfl)
  have sp : s.reg 2 = c.cpu.reg 2-400#64 := args.2.2.2.trans started.stack
  have sm : s.mem = a.mem := args.2.2.1
  have factor : s.reg 19 = (multipliersArea base).base := args.1.trans (by
    rw [started.pc,multipliersArea,BitVec.add_assoc]; rfl)
  have coordinates (y : Bool) : readCoordinate s.mem (workCoordinate c.cpu y).base = affineTarget y (originalPoint c.cpu) := by
    rw [sm]
    exact aff y
  have xReady : ConjugateReady c false s := ⟨pc,sp,(coordinates false).symm ▸ affine_reduced _ false,ctx⟩
  obtain ⟨mid,nX,mX,x⟩ := coordinate_serial xReady factor
  let xDone := x.result
  have untouched (p : Addr) (fit : (workCoordinate c.cpu true).Contains p) : mid.mem.cells p = s.mem.cells p :=
    xDone.outside p (fun h => work_disjoint c p ⟨h,fit⟩)
      (fun h => (mul_windows c true).targetRight p ⟨fit,h⟩)
      (fun h => (mul_windows c true).stackTarget p ⟨h,fit⟩)
  have yValue : readCoordinate mid.mem (workCoordinate c.cpu true).base = affineTarget true (originalPoint c.cpu) :=
    (coordinate_agree (mul_windows c true).target untouched).trans (coordinates true)
  have yReady : ConjugateReady c true mid := ⟨xDone.pc,xDone.sp,yValue.symm ▸ affine_reduced _ true,xDone.context⟩
  obtain ⟨out,nY,mY,y⟩ := coordinate_serial yReady ((xDone.registers 19 (by decide)).trans factor)
  let yDone := y.result
  have stableRegs (reg : Reg) (member : reg ∈ coordinateRegs) (notPool : reg ≠ 19) :
      out.reg reg = a.reg reg := by
    have preserved : s.reg reg = a.reg reg := by
      apply run_keeps_register
      simp only [coordinateRegs,List.mem_cons,List.not_mem_nil,or_false] at member
      rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl
      all_goals first | decide +kernel | exact False.elim (notPool rfl)
    exact (yDone.registers reg member).trans ((xDone.registers reg member).trans preserved)
  have keptXY (p : Addr) (fit : (workCoordinate c.cpu false).Contains p) : out.mem.cells p = mid.mem.cells p :=
    yDone.outside p (fun h => work_disjoint c p ⟨fit,h⟩)
      (fun h => (mul_windows c false).targetRight p ⟨fit,h⟩)
      (fun h => (mul_windows c false).stackTarget p ⟨h,fit⟩)
  have affinePlatform := affine_keeps_platform serial
  have past (p : Addr) (h : ¬(frame c.cpu).Contains p) : out.mem.cells p = c.cpu.mem.cells p := by
    have step {y : Bool} {u v : CPU} (e : CoordinateResult c y u v) :=
      e.outside p (fun q => h ((mul_windows c y).targetIn p q))
        (fun q => h ((mul_windows c y).rightIn p q)) (fun q => h ((mul_windows c y).stackIn p q))
    exact (step yDone).trans ((step xDone).trans ((congrArg (fun m : Arm64.Memory => m.cells p) sm).trans
      ((started.outside p (fun q => h (affine_frame_inside c p q)) (fun q => h (affine_scratch_inside c p q))).trans
        ((affine_entry c).unchanged p h))))
  have save (p : Addr) (h : (saved c.cpu).Contains p) :
      out.mem.cells p = (affineCPU c.cpu).mem.cells p := by
    have regular {y : Bool} {u v : CPU} (e : CoordinateResult c y u v) :=
      e.outside p
        (fun q => (show (workCoordinate c.cpu y).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by cases y <;> decide)
            (by change 1936+104 ≤ 2048; decide)) p ⟨q,h⟩)
        (fun q => (show (temporary c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1936+104 ≤ 2048; decide)) p ⟨q,h⟩)
        (fun q => (show (multiplyStack c.cpu).Disjoint (saved c.cpu) from
          regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1936+104 ≤ 2048; decide)) p ⟨q,h⟩)
    have before := started.outside p
      (fun q => (show (affineFrame c.cpu).Disjoint (saved c.cpu) from
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1936+104 ≤ 2048; decide)) p ⟨q,h⟩)
      (fun q => (show (affineScratch c.cpu).Disjoint (saved c.cpu) from
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1936+104 ≤ 2048; decide)) p ⟨q,h⟩)
    exact (regular yDone).trans ((regular xDone).trans ((congrArg (fun m : Arm64.Memory => m.cells p) sm).trans before))
  have final : ThroughCoordinates c out := by
    refine ⟨yDone.pc,yDone.sp,(stableRegs _ (by decide) (by decide)).trans started.input,
      (stableRegs _ (by decide) (by decide)).trans started.output,(stableRegs _ (by decide) (by decide)).trans started.mask,
      ⟨(stableRegs _ (by decide) (by decide)).trans affinePlatform.1,(stableRegs _ (by decide) (by decide)).trans affinePlatform.2⟩,
      ?_,past,save,yDone.context⟩
    intro b
    cases b
    · have result := xDone.value
      rw [coordinates false] at result
      exact (coordinate_agree (mul_windows c false).target keptXY).trans result
    · have result := yDone.value
      rw [yValue] at result
      exact result
  let trace := observations multiplierSetup a ++ coordinateTrace false s nX mX ++ coordinateTrace true mid nY mY
  have path : Native c a trace out := by
    simpa only [trace,List.append_assoc] using
      Native.append (.wrapper started.ctx setup) (.append (coordinate_native xReady x) (coordinate_native yReady y))
  exact ⟨out,trace,⟨path,final,xReady,⟨mid,nX,mX,nY,mY,x,yReady,y,rfl⟩⟩⟩

end Crypto.BlsPsi.RISCV64
