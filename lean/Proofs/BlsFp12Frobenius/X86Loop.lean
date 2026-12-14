import Proofs.BlsFp12Frobenius.X86PublicLane

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView Event)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.X86_64 (pushedMemory savedBase frame_saved_outside frame_saved_memory)

structure LoopPosition (base : Val) (initial current : Cpu) (n : Nat) : Prop where
  pointers : Pointers base initial current n
  pc : current.rip = (if n = 6 then base + 193#64 else base + 30#64)
  live : current.ms = none
  status : n ≠ 0 → current.regs.get .rax = 0#64
  pref : Prefix (input initial) (output initial) (stack initial) (byteView initial.mem) (byteView current.mem) n
  saved : ∀ p, (spill initial).Contains p → (byteView current.mem).cells p = (byteView (pushedMemory initial 6)).cells p

inductive LoopTrace {base : Val} (c : Invocation base) : Nat → Cpu → List Event → Prop where
  | capture : LoopTrace c 0 (captureState c.cpu) (observeOps Fragment.capture.ops c.cpu)
  | iteration {n : Nat} {start scratchState product : Cpu} {prior prepared finished : List Event}
      (fits : n < 6) (earlier : LoopTrace c n start prior) (ready : ReadyLane base c.cpu start ⟨n, fits⟩)
      (prepare : PrepareTrace base c start scratchState ⟨n, fits⟩ prepared)
      (scratchFacts : ScratchLane base c.cpu start scratchState ⟨n, fits⟩)
      (multiply : ProductTrace base c scratchState ⟨n, fits⟩ finished)
      (result : CompletedLane base c.cpu start product ⟨n, fits⟩)
      (live : (execute count product).ms = none)
      (prepareCount : prepared.length = prepareSteps) (productCount : finished.length = productSteps) :
      LoopTrace c (n + 1) (execute count product)
        (((prior ++ prepared) ++ finished) ++ observeOps count product)

attribute [local irreducible] execute

set_option maxRecDepth 18000 in
set_option maxHeartbeats 7500000 in
theorem loop_next {base : Val} (c : Invocation base) {s : Cpu} {early : List Event}
    (prior : Path base c.authority c.cpu early s) (i : Fin 6) (ready : LoopPosition base c.cpu s i.val)
    (trace : LoopTrace c i.val s early) :
    ∃ out events, Path base c.authority c.cpu events out ∧ LoopPosition base c.cpu out (i.val+1) ∧ LoopTrace c (i.val+1) out events := by
  have valid : i.val ≠ 6 := Nat.ne_of_lt i.isLt
  have atLane : ReadyLane base c.cpu s i := ⟨ready.pointers, by simpa only [if_neg valid] using ready.pc, ready.live, ready.pref⟩
  obtain ⟨scratchState, _, preparation, scratchLane, prepCount, prepTrace⟩ := prepare_lane c i atLane prior
  have path := prior.append preparation
  obtain ⟨product, _, productPath, complete, productCount, mulTrace⟩ := product_stage c i scratchLane path
  have beforeCount := path.append productPath
  have target : canonical (base + 30#64) = true := by
    have exec := ((c.executeImage .wrapper).code 30 (by cases ‹FeatureProfile› with | mk fast => cases fast <;> decide +kernel)).1
    exact exec
  obtain ⟨pc, registers, memory, live⟩ := counted base product i complete.pc complete.live complete.pointers.index target
  let out := execute count product
  obtain ⟨_, countPath, _, _, countExact⟩ := local_fragment c .count complete.pc
    (beforeCount.loaded c c.placed .wrapper) (count_grants c.authority product) live
  have finishPc : out.rip = (if i.val + 1 = 6 then base + 193#64 else base + 30#64) := by
    by_cases last : i.val = 5
    · have here : i.val + 1 = 6 := by omega
      simpa only [if_pos last, if_pos here] using pc
    · have here : i.val + 1 ≠ 6 := by omega
      simpa only [if_neg last, if_neg here] using pc
  have kept : Pointers base c.cpu out (i.val + 1) := by
    have same : out.regs = _ := registers
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [same, Regs.get_set_ne _ _ _ _ (by decide)]; exact complete.pointers.dst
    · rw [same, Regs.get_set_ne _ _ _ _ (by decide)]; exact complete.pointers.src
    · rw [same, Regs.get_set_ne _ _ _ _ (by decide)]; exact complete.pointers.factor
    · rw [same, Regs.get_set_same]
    · rw [same, Regs.get_set_ne _ _ _ _ (by decide)]; exact complete.pointers.stack
  have memoryEq : out.mem = product.mem := memory
  have next := Prefix.advance ready.pref complete.flow c.inputValid c.outputValid (.inr c.placement) c.stackInput c.stackOutput
  have zero : out.regs.get .rax = 0#64 := by
    have same : out.regs = _ := registers
    rw [same, Regs.get_set_ne _ _ _ _ (by decide)]; exact complete.status
  refine ⟨out, _, beforeCount.append countPath, ⟨kept, finishPc, live, fun _ => zero, ?_, ?_⟩, ?_⟩
  · rw [memoryEq]
    exact next
  · intro p held
    rw [memoryEq]
    exact (complete.spilled p held).trans (ready.saved p held)
  · rw [countExact]
    exact .iteration i.isLt trace atLane prepTrace scratchLane mulTrace complete live prepCount productCount

set_option maxRecDepth 17000 in
set_option maxHeartbeats 3000000 in
theorem loop_start {base : Val} (c : Invocation base) :
    ∃ events, Path base c.authority c.cpu events (captureState c.cpu) ∧
      LoopPosition base c.cpu (captureState c.cpu) 0 ∧ LoopTrace c 0 (captureState c.cpu) events := by
  have cap := capture_effect c.cpu c.live
  have pc : c.cpu.rip = base + BitVec.ofNat 64 Fragment.capture.offset := by simpa [Fragment.offset] using c.pc
  have capPc : (captureState c.cpu).rip = base + 30#64 := cap.pc.trans (congrArg (· + 30#64) c.pc)
  have capPtrs : Pointers base c.cpu (captureState c.cpu) 0 :=
    ⟨cap.pointers.dst, cap.pointers.src, cap.pointers.factor.trans (congrArg powers c.pc),
      cap.pointers.index, cap.pointers.stack⟩
  obtain ⟨events, path, _, _, captureExact⟩ := local_fragment c .capture pc (c.placed .wrapper) (prepare_grants c) cap.live
  have keep (p : Val) (out : ¬(stack c.cpu).Contains p) :
      (byteView (captureState c.cpu).mem).cells p = (byteView c.cpu.mem).cells p := by
    rw [cap.mem]
    have frame : ¬(spill c.cpu).Contains p := fun hit => out (spill_inside c p hit)
    have far := Crypto.ARM64.Imported.caller_outside_delta _ (spill_valid c) p frame
    rw [spill_base] at far
    have same := frame_saved_outside .entry c.cpu p far
    rw [frame_saved_memory] at same
    simp only [byteView, Arm64.Memory.ofFn, same]
  refine ⟨events, path, ⟨capPtrs, capPc, cap.live, fun h => False.elim (h rfl), ⟨?_, ?_, ?_⟩, ?_⟩, ?_⟩
  · intro i h
    exact (Nat.not_lt_zero i.val h).elim
  · intro i _
    apply fp2_bytes_agree _ _ (lane_valid c.inputValid i)
    intro p held
    exact keep p (fun hit => c.stackInput p ⟨hit, lane_inside c.inputValid i p held⟩)
  · exact fun p away _ => keep p away
  · intro p _
    rw [cap.mem]
  · rw [captureExact]
    exact .capture

theorem loop_complete {base : Val} (c : Invocation base) :
    ∃ out events, Path base c.authority c.cpu events out ∧ LoopPosition base c.cpu out 6 ∧ LoopTrace c 6 out events := by
  have bounded (n : Nat) (fits : n ≤ 6) :
      ∃ out events, Path base c.authority c.cpu events out ∧ LoopPosition base c.cpu out n ∧ LoopTrace c n out events := by
    induction n with
    | zero =>
      obtain ⟨events, path, facts, trace⟩ := loop_start c
      exact ⟨_, events, path, facts, trace⟩
    | succ n ih =>
      obtain ⟨before, events, path, ready, trace⟩ := ih (by omega)
      exact loop_next c path ⟨n, by omega⟩ ready trace
  exact bounded 6 (by decide)

end Crypto.BlsFp12Frobenius.X86_64
