import Proofs.BlsPsi.X86ADXThroughCoordinates
import Proofs.BlsPsi.X86ADXSavedWords
import Proofs.BlsPsi.NormalizationValue

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView savedReg)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsPsi2 (readCoordinate readState coordinateArea coordinate_inside)
open Crypto.HMACSHA256 (regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta read8_of_cell)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Mul (read_field_agree)

structure TailResult {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  point : readState (byteView s.mem) (resultArea c.cpu).base = reference (originalPoint c.cpu)
  status : s.regs.get .rax = 0#64
  ret : s.rip = c.cpu.mem.readSize .q (incoming c.cpu).base
  stack : s.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  regs : ∀ i : Fin 6, s.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  memory : ∀ p, ¬(frame c.cpu).Contains p → ¬(resultArea c.cpu).Contains p → s.mem.read p = c.cpu.mem.read p
  live : s.ms = none

def selectStart (s : Cpu) : Cpu := execute selectArguments (normalizedCPU s)
def afterSelect (s : Cpu) : Cpu := selectionMany (selectStart s) 36
def finished (s : Cpu) : Cpu := execute returnWithStatus (afterSelect s)

def tailTrace (s : Cpu) : List Event :=
  let a := normalizedCPU s
  let q := selectStart s
  let r := afterSelect s
  normalizeTrace s ++ localTrace selectArguments a ++
    selectionSchedule q.rip (q.regs.get .rsi) (q.regs.get .rdi) (q.regs.get .r8) 36 ++
    (localTrace [clearLo .rax] r ++ localTrace epilogue (step (clearLo .rax) r))

private theorem scratch_state {base : Val} (c : Invocation base) :
    (BlsPsi2.stateArea (scratch c.cpu).base).Valid := scratch_valid c

private theorem normalized_frame {base : Val} {c : Invocation base} {s : Cpu} {finite : Bool}
    (n : NormalizedCandidate c s finite) :
    byteView (normalizedCPU s).mem = normalizedMemory (byteView s.mem) (scratch c.cpu).base (oneArea base).base := by
  rw [n.high,n.low,normalizedMemory]
  rfl

set_option maxRecDepth 18000 in
set_option maxHeartbeats 15000000 in
theorem complete_tail {base : Val} {c : Invocation base} {s : Cpu} (b : ThroughCoordinates c s) :
    Native c s (tailTrace s) (finished s) ∧ TailResult c (finished s) := by
  let a := normalizedCPU s
  let q := selectStart s
  let r := afterSelect s
  have n := normalized_candidate b.ready
  obtain ⟨setup,entered⟩ := selection_entry n.ready
  let e : SelectionEntry c q (finite c.cpu) := entered
  have rights := selection_regions e
  have insn : q.rip = base+BitVec.ofNat 64 selectionSite := e.pc
  have loop := selection_many_replay insn (e.code .wrapper) (c.rights .wrapper) e.live rights
    (selection_rights e) (finite c.cpu) e.mask e.count 36 (by decide)
  have canonicalPC := (c.rights .wrapper).code selectionSite (by decide +kernel)
  have start : canonical q.rip = true := by rw [insn]; exact canonicalPC.1
  have chosen : Selected q r (finite c.cpu) 36 := many_selected q rights _ e.mask e.count e.live start 36 (by decide)
  have qp : q.mem = a.mem := by
    change (execute selectArguments a).mem = a.mem
    rw [select_arguments a n.ready.live]
  have rPC : r.rip = base+586#64 := chosen.pc.trans (by rw [if_pos rfl,e.pc,BitVec.add_assoc]; rfl)
  have selectedMemory : byteView r.mem = writeWords (byteView a.mem) (resultArea c.cpu).base
      (fun i => (byteView a.mem).read64 ((if finite c.cpu then (scratch c.cpu).base else (pointArea c.cpu).base) +
        BitVec.ofNat 64 (8 * i))) 36 := by
    have worked := chosen.memory
    change byteView r.mem = writeWords (byteView q.mem) (q.regs.get .r8) (chosenWord q (finite c.cpu)) 36 at worked
    unfold chosenWord at worked
    rw [e.result,e.new,e.old,qp] at worked
    exact worked
  have rm (p : Val) (away : ¬(resultArea c.cpu).Contains p) : r.mem.read p = a.mem.read p := by
    change (byteView r.mem).read8 p = (byteView a.mem).read8 p
    apply read8_of_cell p
    rw [selectedMemory]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.resultValid p away)
  have norm (p : Val) (away : ¬(scratch c.cpu).Contains p) : a.mem.read p = s.mem.read p := by
    change (byteView a.mem).read8 p = (byteView s.mem).read8 p
    apply read8_of_cell p
    rw [normalized_frame n]
    exact normalized_outside (scratch_state c) p
      (fun h => away (coordinate_inside (scratch_state c) 2 p h))
  have retained (p : Val) (outside : ¬(frame c.cpu).Contains p) (out : ¬(resultArea c.cpu).Contains p) :
      r.mem.read p = c.cpu.mem.read p :=
    (rm p out).trans ((norm p (fun h => outside (work_inside c h))).trans (b.outside p outside))
  have savedWords : StackWords c.cpu r := by
    apply return_words (c := c)
    · intro p h
      have shared : (scope base c.cpu).shared p := .inr (.inr (.inl h))
      exact retained p (fun k => c.separated p (.inr k) shared) (fun k => c.separated p (.inl k) shared)
    · intro p h
      have room : (scratch c.cpu).Disjoint (saved c.cpu) :=
        regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1816+48 ≤ 1864; decide)
      exact (rm p (fun k => c.resultStack p ⟨k,saved_inside c p h⟩)).trans
        ((norm p (fun k => room p ⟨k,h⟩)).trans (b.keptSaved p h))
  obtain ⟨exit,ret,status⟩ := finish_zero (c := c) rPC (chosen.stack.trans e.stack) chosen.live
    (loop.keeps_code (c.rights .wrapper) (e.code .wrapper)) savedWords
  have first := n.execution.append (setup.append loop)
  have path : Native c s (tailTrace s) (finished s) := by
    simpa only [tailTrace,List.append_assoc] using Native.append (.wrapper first) (.wrapper exit)
  let p := (pointArea c.cpu).base
  let scratchPtr := (scratch c.cpu).base
  have axis (y : Bool) : (workCoordinate c.cpu y).base = (coordinateArea scratchPtr (if y then 1 else 0)).base := by
    cases y <;> rfl
  have old (address : Val) (h : (BlsPsi2.stateArea p).Contains address) :
      (byteView a.mem).cells address = (byteView c.cpu.mem).cells address := by
    apply congrArg (fun b => some (none,b))
    have away : ¬(frame c.cpu).Contains address := fun w => c.pointStack address ⟨h,w⟩
    exact (norm address (fun w => away (work_inside c w))).trans (b.outside address away)
  have one : (readWords (byteView s.mem) (oneArea base).base).value = BlsPsi2.montgomeryOne := by
    have fixed : readWords (byteView s.mem) (oneArea base).base =
        readWords (byteView c.cpu.mem) (oneArea base).base := by
      apply read_field_agree _ c.oneValid
      intro p h
      apply congrArg (fun b => some (none,b))
      exact b.outside p (fun clash => c.separated p (.inr clash) (.inr (.inl (.inr (.inl h)))))
    rw [fixed,← Crypto.BlsFp2Inverse.X86_64.limbs_view]
    exact c.oneValue
  have x : readCoordinate (byteView a.mem) (coordinateArea scratchPtr 0).base = ARM64.candidateTarget false (originalPoint c.cpu) := by
    rw [show byteView a.mem = _ from normalized_frame n,normalized_axis (scratch_state c) 0 (by decide)]
    change readCoordinate (byteView s.mem) (coordinateArea scratchPtr (if false then 1 else 0)).base = _
    rw [← axis false]
    exact b.coefficients false
  have y : readCoordinate (byteView a.mem) (coordinateArea scratchPtr 1).base = ARM64.candidateTarget true (originalPoint c.cpu) := by
    rw [show byteView a.mem = _ from normalized_frame n,normalized_axis (scratch_state c) 1 (by decide)]
    change readCoordinate (byteView s.mem) (coordinateArea scratchPtr (if true then 1 else 0)).base = _
    rw [← axis true]
    exact b.coefficients true
  have z : readCoordinate (byteView a.mem) (coordinateArea scratchPtr 2).base = (BlsPsi2.montgomeryOne,0) := by
    rw [show byteView a.mem = _ from normalized_frame n]
    exact normalized_z (scratch_state c) one
  have computed : readState (byteView r.mem) (resultArea c.cpu).base = reference (originalPoint c.cpu) := by
    rw [selectedMemory]
    exact selection_value c.pointValid c.canonicalPoint old x y z
  have clearMemory : (step (clearLo .rax) r).mem = r.mem := by rw [cleared r .rax chosen.live]
  have memory : (finished s).mem = r.mem := ret.memory.trans clearMemory
  refine ⟨path,⟨?_,status,ret.pc,ret.sp,ret.keep,?_,ret.live⟩⟩
  · rw [memory]; exact computed
  · intro p away out; rw [memory]; exact retained p away out

end Crypto.BlsPsi.X86_64.ADX
