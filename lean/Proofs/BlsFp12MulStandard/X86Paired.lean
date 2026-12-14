import Proofs.BlsFp12MulStandard.DataAgreement
import Proofs.BlsFp12MulStandard.X86Stages
import Proofs.BlsFp12MulStandard.X86Finish
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp12MulStandard.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64 platformState savedReg)
open Crypto.AES128CTR.X86_64 (observations observations_length)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp2Inverse.X86_64 (ReturnWords limbs_view)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset pushedMemory frame_saved_memory frame_saved_outside frame_saved_word)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (element values fp6_bytes_agree)

def inputValue (s : Cpu) := element (byteView s.mem) ((layout s).base .input)
def otherValue (s : Cpu) := element (byteView s.mem) ((layout s).base .other)
def outputValue (s t : Cpu) := values (byteView t.mem) ((layout s).base .result)

private theorem input_cells {base : Val} (c : Invocation base)
    (cap : Captured c.cpu (captureState c.cpu)) (p : Val) (inside : (inputArea c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
  captured_outside c cap p (fun frame => c.inputStack p ⟨inside, saved_region_inside c p frame⟩)

private theorem other_cells {base : Val} (c : Invocation base)
    (cap : Captured c.cpu (captureState c.cpu)) (p : Val) (inside : (otherArea c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p :=
  captured_outside c cap p (fun frame => c.otherStack p ⟨inside, saved_region_inside c p frame⟩)

private theorem input_agrees {base : Val} (c : Invocation base) (cap : Captured c.cpu (captureState c.cpu)) (i : Fin 2) :
    coefficients (layout c.cpu) (byteView (captureState c.cpu).mem) .input i =
      coefficients (layout c.cpu) (byteView c.cpu.mem) .input i := by
  apply fp6_bytes_agree _ _ (field_valid (valid_layout c) .input i)
  intro p hit
  exact input_cells c cap p (field_inside (valid_layout c) .input i p hit)

private theorem other_agrees {base : Val} (c : Invocation base) (cap : Captured c.cpu (captureState c.cpu)) (i : Fin 2) :
    coefficients (layout c.cpu) (byteView (captureState c.cpu).mem) .other i =
      coefficients (layout c.cpu) (byteView c.cpu.mem) .other i := by
  apply fp6_bytes_agree _ _ (field_valid (valid_layout c) .other i)
  intro p hit
  exact other_cells c cap p (field_inside (valid_layout c) .other i p hit)


structure SerialResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu) (otherValue c.cpu)
  status : out.regs.get .rax = 0#64
  returns : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  platform : platformState out = platformState c.cpu
  frame : ∀ p, ¬(frame c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.read p = c.cpu.mem.read p
  live : out.ms = none

private theorem stage_start {base : Val} (c : Invocation base) :
    ∃ events, Path c.cpu c.authority c.cpu events (captureState c.cpu) ∧
      events = observations enter c.cpu ∧
      Cursor c (captureState c.cpu) 26 ∧ Captured c.cpu (captureState c.cpu) ∧
      CanonicalMemory (layout c.cpu) (byteView (captureState c.cpu).mem) [] := by
  have cap := capture_effect c.cpu c.live
  obtain ⟨events, first⟩ := entry_replay c
  have path : Path c.cpu c.authority c.cpu events (captureState c.cpu) := by
    simpa only [List.append_nil] using Path.localSegment first (.nil _)
  have ctx := (Context.initial c).advance (c := c) (fun p noWrite =>
    captured_outside c cap p (fun h => noWrite (.inr (saved_region_inside c p h))))
  exact ⟨events, path, observed first (by decide +kernel), ⟨cap.pc, cap.live, cap.pointers, ctx⟩, cap,
    ⟨fun i => (input_agrees c cap i).symm ▸ c.canonicalInput i,
      fun i => (other_agrees c cap i).symm ▸ c.canonicalOther i, fun _ h => by cases h⟩⟩

private theorem exit_serial {base : Val} (c : Invocation base) {s : Cpu} {headEvents bodyEvents tailEvents : List Event}
    (head : Path c.cpu c.authority c.cpu headEvents (captureState c.cpu))
    (cap : Captured c.cpu (captureState c.cpu))
    (body : StagesResult c (captureState c.cpu) s stages bodyEvents)
    (tail : Path c.cpu c.authority s tailEvents (execute leave s))
    (kept : ReturnWords c.cpu s) : SerialResult c (execute leave s) := by
  have r := return_run body.cursor.pointers body.cursor.live kept
  have value := Flow.output (valid_layout c)
    (show Flow (layout c.cpu) plan (byteView (captureState c.cpu).mem) (byteView s.mem) from body.flow)
  refine ⟨?_, r.result, r.link, r.rsp, r.saved, (head.append (body.path.append tail)).platform, ?_, r.live⟩
  · rw [outputValue, r.memory]
    exact value.trans (by rw [element_agree c.inputValid (input_cells c cap), element_agree c.otherValid (other_cells c cap)]; rfl)
  · intro p frame out
    rw [r.memory]
    apply Crypto.BlsFp6Mul.X86_64.byte_from_cells
    exact (body.outside p (fun h => frame (child_inside c p h)) (fun h => frame (work_inside c p h))
      (fun h => frame (sums_inside c p h)) out).trans
      (captured_outside c cap p (fun h => frame (saved_region_inside c p h)))

private theorem stage_exit {base : Val} (c : Invocation base) {s : Cpu} {headEvents bodyEvents}
    (head : Path c.cpu c.authority c.cpu headEvents (captureState c.cpu))
    (cap : Captured c.cpu (captureState c.cpu)) (body : StagesResult c (captureState c.cpu) s stages bodyEvents) :
    ∃ events, Path c.cpu c.authority s events (execute leave s) ∧
      events = observations leave s ∧ SerialResult c (execute leave s) := by
  have words := saved_words c cap body.outside
  obtain ⟨events, tail⟩ := leave_replay c body.cursor.pointers body.cursor.live words body.cursor.pc body.cursor.ctx
  have path : Path c.cpu c.authority s events (execute leave s) := by
    simpa only [List.append_nil] using Path.localSegment tail (.nil _)
  exact ⟨events, path, observed tail (by decide +kernel), exit_serial c head cap body path words⟩

def instructionBound : Nat := enter.length + stageBudget stages + leave.length

set_option maxRecDepth 17000 in
set_option maxHeartbeats 7500000 in
theorem paired {base : Val} (c d : Invocation base) (same : Public c.cpu d.cpu) :
    ∃ outL outR trace, trace.length ≤ instructionBound ∧
      Path c.cpu c.authority c.cpu trace outL ∧ Path d.cpu d.authority d.cpu trace outR ∧
      SerialResult c outL ∧ SerialResult d outR := by
  obtain ⟨headL, firstL, obsL, left, capL, valuesL⟩ := stage_start c
  obtain ⟨headR, firstR, obsR, right, capR, valuesR⟩ := stage_start d
  have samePC := c.pc.trans d.pc.symm
  have startsMatch : headL = headR :=
    obsL.trans ((enter_public samePC same.stack c.live d.live).trans obsR.symm)
  have init : initialized [] (stages.map Prod.fst) = true := by decide +kernel
  obtain ⟨s, t, body, limit, middleL, middleR⟩ := stages_pair c d same.layout
    stages 26 [] left right valuesL valuesR (fun _ h => h) fragments.2.1 init confirmed_plan
  obtain ⟨tailL, lastL, endL, serialL⟩ := stage_exit c firstL capL middleL
  obtain ⟨tailR, lastR, endR, serialR⟩ := stage_exit d firstR capR middleR
  have endPc := middleL.cursor.pc.trans ((congrArg (· + 233#64) samePC).trans middleR.cursor.pc.symm)
  have endStack := middleL.cursor.pointers.work.trans
    ((congrArg (fun l : Layout => l.base .scratch) same.layout).trans middleR.cursor.pointers.work.symm)
  have endsMatch := endL.trans ((leave_public endPc endStack middleL.cursor.live middleR.cursor.live).trans endR.symm)
  refine ⟨_, _, headL ++ (body ++ tailL), ?_, firstL.append (middleL.path.append lastL), ?_, serialL, serialR⟩
  · simp only [List.length_append, obsL, endL, observations_length, instructionBound]
    omega
  · rw [startsMatch, endsMatch]
    exact firstR.append (middleR.path.append lastR)

end Crypto.BlsFp12MulStandard.X86_64
