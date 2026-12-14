import Proofs.BlsFp12MulLineStandard.X86Child
import Proofs.HMACSHA256.X86FrameMemory

namespace Crypto.BlsFp12MulLineStandard.X86_64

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
open Crypto.BlsFp6Mul (reduced coefficients)

structure Public (s t : Cpu) : Prop where
  input : s.regs.get .rdi = t.regs.get .rdi
  line : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  stack : s.regs.get .rsp = t.regs.get .rsp
  link : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem Public.layout {s t : Cpu} (p : Public s t) : layout s = layout t := by
  unfold X86_64.layout frame
  rw [p.input, p.line, p.output, p.stack]

def spillRegion (s : Cpu) := regionSlice (frame s) 1656 48

private theorem saved_region_valid {base : Val} (c : Invocation base) : (spillRegion c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1656 + 48 ≤ 1704; decide)

private theorem saved_region_inside {base : Val} (c : Invocation base) (p : Val)
    (holds : (spillRegion c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1656 + 48 ≤ 1704; decide) p holds

private theorem save_base (s : Cpu) : (spillRegion s).base = savedBase s := by
  have eq (sp : Val) : sp - 1704#64 + 1656#64 = sp - 48#64 := by bv_omega
  exact eq (s.regs.get .rsp)

private theorem captured_outside {base : Val} (c : Invocation base) (cap : Captured c.cpu (captureState c.cpu))
    (p : Val) (outside : ¬(spillRegion c.cpu).Contains p) :
    (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
  rw [cap.mem]
  apply congrArg (fun value => some (none, value))
  rw [← frame_saved_memory .entry]
  apply frame_saved_outside
  rw [← save_base]
  exact caller_outside_delta _ (saved_region_valid c) p outside

def inputValue (s : Cpu) : Inputs := fun b => (readFp6 (byteView s.mem) ((layout s).inputBase b)).bytes
def outputValue (s t : Cpu) :=
  ((readFp6 (byteView t.mem) (layout s).resultBase).values,
   (readFp6 (byteView t.mem) ((layout s).resultBase + 288#64)).values)

set_option maxHeartbeats 4000000 in
theorem output_tuple (s t : Cpu) :
    outputValue s t = ((read (layout s) t.mem (.work 5), read (layout s) t.mem (.work 6), read (layout s) t.mem (.work 7)),
      (read (layout s) t.mem (.work 8), read (layout s) t.mem (.work 9), read (layout s) t.mem (.work 10))) := by
  unfold outputValue readFp6 Crypto.BlsFp6Neg.Coefficients.values Crypto.BlsFp6Neg.gatherFp6 read
  simp only [Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset,
    Crypto.BlsFp6Neg.readFp2, Crypto.BlsFp2Add.Coefficients.values, ← limbs_view, Operand.address, Operand.offset, Operand.group, Layout.group, BitVec.add_assoc]
  rfl

private theorem input_agrees {base : Val} (c : Invocation base) (cap : Captured c.cpu (captureState c.cpu)) (i : Fin 3 × Fin 3) :
    read (layout c.cpu) (captureState c.cpu).mem (.input i) = read (layout c.cpu) c.cpu.mem (.input i) := by
  apply read_agree (valid_layout c)
  intro p hit
  apply captured_outside c cap p
  exact fun frame => c.inputStack i.1 p ⟨Operand.inside (valid_layout c) (.input i) hit,
    saved_region_inside c p frame⟩

private theorem input_coeffs (s : Cpu) (i : Fin 3 × Fin 3) :
    read (layout s) s.mem (.input i) = inputs (inputValue s) i := by
  rcases i with ⟨b, i⟩
  fin_cases i <;>
    simp [inputs, inputValue, readFp6, read, Crypto.BlsFp6Neg.gatherFp6, coefficients, Crypto.BlsFp6MulV.representative,
      Crypto.BlsFp6Neg.Coefficients.bytes, Crypto.BlsFp2Add.Coefficients.bytes, Crypto.BlsFpNeg.ofLE_words,
      Operand.address, Operand.offset, Operand.group, Layout.group, Crypto.BlsFp6Neg.readFp2,
      Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset, ← limbs_view]

private theorem saved_words {base : Val} (c : Invocation base) {s : Cpu} {events}
    (head : Captured c.cpu (captureState c.cpu))
    (body : StagesResult c (captureState c.cpu) s stages events) :
    ReturnWords c.cpu s := by
  have keep (p : Val) (hit : (spillRegion c.cpu).Contains p) :
      (byteView s.mem).cells p = (byteView (pushedMemory c.cpu 6)).cells p := by
    have noChild : ¬(layout c.cpu).child.Contains p := by
      intro overlap
      rw [child_slice] at overlap
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1656 + 48 ≤ 1704; decide) p ⟨overlap, hit⟩
    have noWork : ¬((layout c.cpu).group .work).Contains p := by
      intro overlap
      rw [work_slice] at overlap
      exact regionSlices_disjoint _ _ _ _ _ (frame_valid c)
        (by decide) (by change 1656 + 48 ≤ 1704; decide) p ⟨overlap, hit⟩
    rw [← head.mem]
    exact body.outside p noChild noWork (fun overlap => c.outputStack p ⟨overlap, saved_region_inside c p hit⟩)
  refine ⟨?_, ?_⟩
  · rw [byteView_read64, byteView_read64]
    apply read64_eq_of_cells
    intro j
    have src := caller_region_contains_offset (incoming c.cpu) c.incomingValid j.val j.isLt
    have away : ¬(frame c.cpu).Contains (c.cpu.regs.get .rsp + BitVec.ofNat 64 j.val) :=
      fun writable => c.separated _ (.inr writable) (.inr (.inr (.inl src)))
    exact (body.outside _ (fun h => away (child_inside c _ h)) (fun h => away (work_inside c _ h))
      (fun h => c.separated _ (.inl h) (.inr (.inr (.inl src))))).trans
      (captured_outside c head _ (fun h => away (saved_region_inside c _ h)))
  · intro k
    have addr : c.cpu.regs.get .rsp - 48#64 + BitVec.ofNat 64 (8 * (5 - k.val)) =
        savedBase c.cpu + BitVec.ofNat 64 (savedOffset k) := rfl
    rw [addr]
    have stable : s.mem.readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) =
        (pushedMemory c.cpu 6).readSize .q (savedBase c.cpu + BitVec.ofNat 64 (savedOffset k)) := by
      rw [byteView_read64, byteView_read64]
      apply read64_eq_of_cells
      intro j
      rw [← save_base c.cpu, BitVec.add_assoc, ← BitVec.ofNat_add]
      apply keep
      apply caller_region_contains_offset _ (saved_region_valid c)
      change 8 * (5 - k.val) + j.val < 48
      have := k.isLt
      have := j.isLt
      omega
    rw [stable, ← frame_saved_memory .entry]
    exact frame_saved_word .entry c.cpu k

structure SerialResult {base : Val} (c : Invocation base) (out : Cpu) : Prop where
  value : outputValue c.cpu out = reference (inputValue c.cpu)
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
      Cursor c (captureState c.cpu) 33 ∧ Captured c.cpu (captureState c.cpu) ∧
      ReducedMemory (read (layout c.cpu)) (captureState c.cpu).mem [] := by
  have cap := capture_effect c.cpu c.live
  obtain ⟨events, first⟩ := entry_replay c
  have path : Path c.cpu c.authority c.cpu events (captureState c.cpu) := by
    simpa only [List.append_nil] using Path.localSegment first (.nil _)
  have ctx := (Context.initial c).advance (c := c) (fun p noWrite =>
    captured_outside c cap p (fun h => noWrite (.inr (saved_region_inside c p h))))
  exact ⟨events, path, observed first (by decide +kernel), ⟨cap.pc, cap.live, cap.pointers, ctx⟩, cap,
    ⟨fun i => (input_agrees c cap i).symm ▸ c.reduced i, fun _ h => by cases h⟩⟩

private theorem exit_serial {base : Val} (c : Invocation base) {s : Cpu} {headEvents bodyEvents tailEvents : List Event}
    (head : Path c.cpu c.authority c.cpu headEvents (captureState c.cpu))
    (cap : Captured c.cpu (captureState c.cpu))
    (body : StagesResult c (captureState c.cpu) s stages bodyEvents)
    (tail : Path c.cpu c.authority s tailEvents (execute leave s))
    (kept : ReturnWords c.cpu s) : SerialResult c (execute leave s) := by
  have r := return_run body.cursor.pointers body.cursor.live kept
  have valid : canonicalInputs (inputValue c.cpu) := fun b i => show Crypto.BlsFp6Mul.reduced (inputs (inputValue c.cpu) (b, i)) from input_coeffs c.cpu (b, i) ▸ c.reduced (b, i)
  have value := Flow.reference
    (show Flow (read (layout c.cpu)) plan (captureState c.cpu).mem s.mem from body.flow)
    (inputValue c.cpu) valid (fun i => (input_agrees c cap i).trans (input_coeffs c.cpu i))
  refine ⟨?_, r.result, r.link, r.rsp, r.saved, (head.append (body.path.append tail)).platform, ?_, r.live⟩
  · rw [output_tuple, r.memory]
    exact value
  · intro p frame out
    rw [r.memory]
    apply Crypto.BlsFp6Mul.X86_64.byte_from_cells
    exact (body.outside p (fun h => frame (child_inside c p h)) (fun h => frame (work_inside c p h)) out).trans
      (captured_outside c cap p (fun h => frame (saved_region_inside c p h)))

private theorem stage_exit {base : Val} (c : Invocation base) {s : Cpu} {headEvents bodyEvents}
    (head : Path c.cpu c.authority c.cpu headEvents (captureState c.cpu))
    (cap : Captured c.cpu (captureState c.cpu)) (body : StagesResult c (captureState c.cpu) s stages bodyEvents) :
    ∃ events, Path c.cpu c.authority s events (execute leave s) ∧
      events = observations leave s ∧ SerialResult c (execute leave s) := by
  have words := saved_words c cap body
  obtain ⟨events, tail⟩ := leave_replay c body.cursor.pointers body.cursor.live words body.cursor.pc body.cursor.ctx
  have path : Path c.cpu c.authority s events (execute leave s) := by
    simpa only [List.append_nil] using Path.localSegment tail (.nil _)
  exact ⟨events, path, observed tail (by decide +kernel), exit_serial c head cap body path words⟩

def instructionBound : Nat := enter.length + stageBudget childBound stages + leave.length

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
  obtain ⟨s, t, body, limit, middleL, middleR⟩ := stages_pair childBound child_pair c d same.layout
    stages 33 [] left right valuesL valuesR (fun _ h => h) fragments.2.1 init confirmed_plan
  obtain ⟨tailL, lastL, endL, serialL⟩ := stage_exit c firstL capL middleL
  obtain ⟨tailR, lastR, endR, serialR⟩ := stage_exit d firstR capR middleR
  have endPc := middleL.cursor.pc.trans ((congrArg (· + 967#64) samePC).trans middleR.cursor.pc.symm)
  have endStack := middleL.cursor.pointers.work.trans
    ((congrArg Layout.workBase same.layout).trans middleR.cursor.pointers.work.symm)
  have endsMatch := endL.trans ((leave_public endPc endStack middleL.cursor.live middleR.cursor.live).trans endR.symm)
  refine ⟨_, _, headL ++ (body ++ tailL), ?_, firstL.append (middleL.path.append lastL), ?_, serialL, serialR⟩
  · simp only [List.length_append, obsL, endL, observations_length, instructionBound]
    omega
  · rw [startsMatch, endsMatch]
    exact firstR.append (middleR.path.append lastR)

end Crypto.BlsFp12MulLineStandard.X86_64
