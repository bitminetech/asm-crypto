import Proofs.BlsFp6Sub.X86Outer

namespace Crypto.BlsFp6Sub.X86_64

open X86
open Crypto.X86_64 (byteView)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFpNeg.X86_64 (memoryWords)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.HMACSHA256.X86_64 (store64_outside)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

local notation "F2" => Crypto.BlsFp2Sub.X86_64.fullRun
local notation "F2dst" => Crypto.BlsFp2Sub.X86_64.destination
local notation "F2left" => Crypto.BlsFp2Sub.X86_64.left
local notation "F2right" => Crypto.BlsFp2Sub.X86_64.right
local notation "F2stack" => Crypto.BlsFp2Sub.X86_64.scratch
local notation "F2link" => Crypto.BlsFp2Sub.X86_64.outerLink
local notation "F2table" => Crypto.BlsFp2Sub.X86_64.modulusTable

private theorem pushed_rsp (start curr : Cpu) (i : Fin 3) (ready : Ready start curr i) :
    (called start.rip i curr).regs.get .rsp = (nestedLink start).base := by
  simp only [called, Regs.get_set_same, ready.stack, nestedLink, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

theorem call_frame (start curr : Cpu) (b : Boundary start) (i : Fin 3) (ready : Ready start curr i)
    (p : Val) (outside : ¬(nestedArea start).Contains p) :
    (called start.rip i curr).mem.read p = curr.mem.read p := by
  have gap : 8 ≤ (p - (nestedLink start).base).toNat :=
    caller_outside_delta _ (nested_link_valid start b) p (fun inside => outside (link_in_nested start b p inside))
  have push : curr.regs.get .rsp - 8#64 = (nestedLink start).base := by
    have := pushed_rsp start curr i ready
    simpa only [called, Regs.get_set_same] using this
  simp only [called, push]
  exact store64_outside _ _ _ _ gap

private theorem table_untouched (s curr : Cpu) (b : Boundary s) (i : Fin 3)
    (progress : MemoryProgress s curr i.val) :
    readWords (byteView curr.mem) (constants s).base = modulusWords := by
  rw [← b.modulus]
  apply words_from_read
  intro k
  have word : (byteView curr.mem).read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) =
      (byteView s.mem).read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) := by
    apply read64_eq_of_cells
    intro j
    let p := (constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val
    have tableByte : (constants s).Contains p := by
      change (constants s).Contains ((constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ b.constantsValid
      change 8 * k.val + j.val < 48
      have := k.isLt
      have := j.isLt
      omega
    simp only [byteView, Arm64.Memory.ofFn]
    apply congrArg (fun value => some (none, value))
    exact clean_before_read s curr b i.val progress p
      (fun held => b.separateTable _ ⟨held, tableByte⟩)
      (fun lane _ written => b.outputTable _ ⟨coefficient_in_full b.dstValid lane written, tableByte⟩)
  rw [word]
  fin_cases k <;> simp [readWords, nthWord, BitVec.add_zero]

structure EntryFacts (s call : Cpu) (lane : Fin 3) : Prop where
  output : F2dst call = coefficientRegion (destination s).base lane
  scratch : F2stack call = nestedScratch s
  expected : Crypto.BlsFp2Sub.X86_64.subtracted call = expectedCoefficient s lane
  boundary : Crypto.BlsFp2Sub.X86_64.Boundary call

theorem child_addresses (s curr : Cpu) (lane : Fin 3) (ready : Ready s curr lane) :
    let call := called s.rip lane curr
    F2dst call = coefficientRegion (destination s).base lane ∧
      F2left call = coefficientRegion (left s).base lane ∧ F2right call = coefficientRegion (right s).base lane ∧
      F2stack call = nestedScratch s ∧ F2link call = nestedLink s ∧ F2table call = constants s := by
  simp only
  refine ⟨?_, ?_, ?_, ?_, ?_, rfl⟩
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((called_reg s.rip lane curr .rdi (by decide)).trans ready.output)
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((called_reg s.rip lane curr .rsi (by decide)).trans ready.left)
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 96)
      ((called_reg s.rip lane curr .rdx (by decide)).trans ready.right)
  · change Crypto.Baseline.Region.mk ((called s.rip lane curr).regs.get .rsp - 64#64) 64 = _
    rw [pushed_rsp s curr lane ready]
    simp [nestedScratch, nestedLink, BitVec.add_sub_cancel]
  · exact congrArg (fun base => Crypto.Baseline.Region.mk base 8) (pushed_rsp s curr lane ready)

private theorem fp2_layout (s : Cpu) (p : Val) :
    Crypto.BlsFp2Sub.X86_64.readCoefficients s p = readFp2 (byteView s.mem) p := by
  simp only [Crypto.BlsFp2Sub.X86_64.readCoefficients, readFp2, Crypto.BlsFp2Sub.X86_64.mem_layout]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem entry_facts (s curr : Cpu) (b : Boundary s) (lane : Fin 3)
    (ready : Ready s curr lane) (progress : MemoryProgress s curr lane.val) :
    EntryFacts s (called s.rip lane curr) lane := by
  let call := called s.rip lane curr
  obtain ⟨out, haveLeft, haveRight, frame, link, pool⟩ := child_addresses s curr lane ready
  have stackSeparate (r : Crypto.Baseline.Region) (hold : (stack s).Disjoint r) :
      (nestedScratch s).Disjoint r := fun p both =>
    hold p ⟨nested_in_stack s p (scratch_in_nested s p both.1), both.2⟩
  have inputWords (r : Crypto.Baseline.Region) (valid : r.Valid) (width : r.bytes = 288)
      (separate : (stack s).Disjoint r)
      (overlap : (destination s).base = r.base ∨ (destination s).Disjoint r) :
      readFp2 (byteView call.mem) (coefficientRegion r.base lane).base =
        readFp2 (byteView s.mem) (coefficientRegion r.base lane).base := by
    have layout : fullRegion r.base = r := by cases r; simp [fullRegion] at width ⊢; omega
    have fit : (fullRegion r.base).Valid := layout.symm ▸ valid
    have unchanged : readFp2 (byteView call.mem) (coefficientRegion r.base lane).base =
        readFp2 (byteView curr.mem) (coefficientRegion r.base lane).base := by
      apply fp2_bytes_agree _ _ (fp2_boundary fit lane)
      intro p inside
      simp only [byteView, Arm64.Memory.ofFn]
      apply congrArg (fun value => some (none, value))
      exact call_frame s curr b lane ready p (fun used => separate p
        ⟨nested_in_stack s p used, layout ▸ coefficient_in_full fit lane inside⟩)
    exact unchanged.trans (clean_input s curr b lane progress r valid width separate overlap)
  have leftData : Crypto.BlsFp2Sub.X86_64.readCoefficients call (F2left call).base =
      readFp2 (byteView s.mem) (coefficientRegion (left s).base lane).base := by
    rw [haveLeft, fp2_layout]
    exact inputWords _ b.leftValid rfl b.separateLeft b.aliasLeft
  have rightData : Crypto.BlsFp2Sub.X86_64.readCoefficients call (F2right call).base =
      readFp2 (byteView s.mem) (coefficientRegion (right s).base lane).base := by
    rw [haveRight, fp2_layout]
    exact inputWords _ b.rightValid rfl b.separateRight b.aliasRight
  have poolWords : memoryWords call (F2table call).base = modulusWords := by
    rw [pool, Crypto.BlsFp2Sub.X86_64.mem_layout, ← table_untouched s curr b lane progress]
    apply words_from_read
    intro k
    have word : (byteView call.mem).read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) =
        (byteView curr.mem).read64 ((constants s).base + BitVec.ofNat 64 (8 * k.val)) := by
      apply read64_eq_of_cells
      intro j
      let p := (constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val
      have inside : (constants s).Contains p := by
        change (constants s).Contains ((constants s).base + BitVec.ofNat 64 (8 * k.val) + BitVec.ofNat 64 j.val)
        rw [BitVec.add_assoc, ← BitVec.ofNat_add]
        apply caller_region_contains_offset _ b.constantsValid
        change 8 * k.val + j.val < 48
        have := k.isLt
        have := j.isLt
        omega
      simp only [byteView, Arm64.Memory.ofFn]
      apply congrArg (fun value => some (none, value))
      exact call_frame s curr b lane ready p (fun hit => b.separateTable _ ⟨nested_in_stack s p hit, inside⟩)
    rw [word]
    fin_cases k <;> simp [readWords, nthWord, BitVec.add_zero]
  refine ⟨out, frame, ?_, ?_⟩
  · unfold Crypto.BlsFp2Sub.X86_64.subtracted expectedCoefficient
    rw [leftData, rightData]
  · refine ⟨ready.live, b.fpTarget, b.fpReturnLow, b.fpReturnHigh, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, poolWords⟩
    · rw [show (F2link call).base = call.regs.get .rsp from rfl, called_read_return]
      exact b.resumeCanonical lane
    · rw [out]; exact coefficient_valid _ b.dstValid lane
    · rw [haveLeft]; exact coefficient_valid _ b.leftValid lane
    · rw [haveRight]; exact coefficient_valid _ b.rightValid lane
    · rw [pool]; exact b.constantsValid
    · rw [frame]; exact scratch_valid s b
    · rw [link]; exact nested_link_valid s b
    · rw [frame, haveLeft]
      exact fun p both => stackSeparate _ b.separateLeft p ⟨both.1, coefficient_in_full b.leftValid lane both.2⟩
    · rw [frame, haveRight]
      exact fun p both => stackSeparate _ b.separateRight p ⟨both.1, coefficient_in_full b.rightValid lane both.2⟩
    · rw [frame, out]
      exact fun p both => stackSeparate _ b.separateOutput p ⟨both.1, coefficient_in_full b.dstValid lane both.2⟩
    · rw [frame, pool]; exact stackSeparate _ b.separateTable
    · rw [frame, link]; exact scratch_link s b
    · rw [out, pool]
      exact fun p both => b.outputTable p ⟨coefficient_in_full b.dstValid lane both.1, both.2⟩
    · rw [out, link]
      exact fun p both => b.separateOutput p
        ⟨nested_in_stack s p (link_in_nested s b p both.2), coefficient_in_full b.dstValid lane both.1⟩
    · rw [out, haveLeft]; exact coefficient_alias b.dstValid b.leftValid b.aliasLeft lane
    · rw [out, haveRight]; exact coefficient_alias b.dstValid b.rightValid b.aliasRight lane
    · rw [leftData]; exact b.leftCanonical lane
    · rw [rightData]; exact b.rightCanonical lane

set_option maxRecDepth 10000 in
set_option maxHeartbeats 6000000 in
theorem advance (s curr : Cpu) (b : Boundary s) (lane : Fin 3)
    (ready : Ready s curr lane) (progress : MemoryProgress s curr lane.val) :
    Returned s (F2 (called s.rip lane curr)) lane ∧ MemoryProgress s (F2 (called s.rip lane curr)) (lane.val + 1) := by
  let call := called s.rip lane curr
  have entry := entry_facts s curr b lane ready progress
  have effect := coefficient_effect call entry.boundary
  have untouched (p : Val) (noStack : ¬(nestedArea s).Contains p)
      (noLane : ¬(coefficientRegion (destination s).base lane).Contains p) :
      (F2 call).mem.read p = curr.mem.read p :=
    (effect.frame p (by rw [entry.output]; exact noLane)
      (by rw [entry.scratch]; exact fun hit => noStack (scratch_in_nested s p hit))).trans
      (call_frame s curr b lane ready p noStack)
  refine ⟨call_result s curr lane ready entry.boundary, ?_, ?_⟩
  · intro p noStack noOutput
    exact (untouched p noStack (noOutput lane (by omega))).trans
      (progress.frame p noStack (fun j earlier => noOutput j (by omega)))
  · intro j included
    by_cases same : j = lane
    · subst j
      have words := effect.value
      rw [entry.output, entry.expected, fp2_layout] at words
      exact words
    · have earlier : j.val < lane.val := by
        have different : j.val ≠ lane.val := fun eq => same (Fin.ext eq)
        omega
      have keep : readFp2 (byteView (F2 call).mem) (coefficientRegion (destination s).base j).base =
          readFp2 (byteView curr.mem) (coefficientRegion (destination s).base j).base := by
        apply fp2_bytes_agree _ _ (fp2_boundary b.dstValid j)
        intro p inside
        simp only [byteView, Arm64.Memory.ofFn]
        apply congrArg (fun value => some (none, value))
        apply untouched
        · intro used
          exact b.separateOutput p ⟨nested_in_stack s p used, coefficient_in_full b.dstValid j inside⟩
        · intro overwritten
          exact coefficients_disjoint b.dstValid b.dstValid (.inl rfl) lane j (Ne.symm same) p ⟨overwritten, inside⟩
      exact keep.trans (progress.words j earlier)

theorem memory_progress_congr {s a b : Cpu} {count : Nat} (same : a.mem = b.mem)
    (progress : MemoryProgress s a count) : MemoryProgress s b count := by
  refine ⟨?_, ?_⟩
  · intro p stack output
    rw [← same]
    exact progress.frame p stack output
  · intro i included
    rw [← same]
    exact progress.words i included

theorem body_effect (s : Cpu) (b : Boundary s) :
    Returned s (thirdReturned s) 2 ∧ MemoryProgress s (thirdReturned s) 3 := by
  have lower := first_setup s b.live
  have initial : MemoryProgress s (firstReady s) 0 :=
    ⟨fun p _ _ => congrArg (fun m : Mem => m.read p) lower.mem, fun i impossible => by omega⟩
  obtain ⟨one, firstMem⟩ := advance s (firstReady s) b 0 (first_ready s b.live) initial
  have mid := next_ready s (firstReturned s) 0 1 one (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  have middleMem : (firstReturned s).mem = (secondReady s).mem :=
    (args_memory 1 (firstReturned s) one.live).symm
  obtain ⟨two, secondMem⟩ := advance s (secondReady s) b 1 mid (memory_progress_congr middleMem firstMem)
  have upper := next_ready s (secondReturned s) 1 2 two (by simp [resume, callOffset, argLength, BitVec.add_assoc])
  have upperMem : (secondReturned s).mem = (thirdReady s).mem :=
    (args_memory 2 (secondReturned s) two.live).symm
  exact advance s (thirdReady s) b 2 upper (memory_progress_congr upperMem secondMem)

end Crypto.BlsFp6Sub.X86_64
