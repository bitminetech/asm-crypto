import Proofs.Ed25519PointMul.ARM64SuffixFrame

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.Ed25519.PointEncode (PointBytes WellFormed)
open Crypto.Ed25519.PointAdd.ARM64 (pointAt)
open Crypto.Ed25519.PublicKey.ARM64
  (SelectInput selectPrefix scalarAddress scalarSelected afterMulLatch)
open Crypto.SHA512Block.RISCV64 (wordOffset)

def scalarRegion (s : State) : Region := ⟨s.readReg64 .x20, 32⟩

structure ScalarInput (s : State) : Prop where
  valid : (scalarRegion s).Valid
  disjoint : (roundStack s).Disjoint (scalarRegion s)
  read : ∀ p, (scalarRegion s).Contains p → s.mem.canRead p 1 = true

theorem ScalarInput.transport {base : Word} {s out : State} {events}
    (c : ScalarInput s) (run : LinkedExecution (image base) s events out)
    (stack : out.sp = s.sp) (scalar : out.readReg64 .x20 = s.readReg64 .x20) :
    ScalarInput out := by
  have frame : roundStack out = roundStack s := by unfold roundStack; rw [stack]
  have input : scalarRegion out = scalarRegion s := by unfold scalarRegion; rw [scalar]
  refine ⟨input.symm ▸ c.valid, frame.symm ▸ input.symm ▸ c.disjoint, ?_⟩
  rw [input]
  exact fun p hp => keepsReadable run p 1 (c.read p hp)

private theorem ChildResult.outsideRound {base : Word} {s out : State} {isAdd : Bool}
    (run : ChildResult s out isAdd) (c : RoundWorkspace base s) (p : Word)
    (outside : ¬(roundStack s).Contains p) : out.mem.cells p = s.mem.cells p := by
  apply run.outside
  · cases isAdd
    · exact fun h => outside (stackSlice c 544 (by decide) h)
    · exact fun h => outside (stackSlice c 736 (by decide) h)
  · cases isAdd
    · exact fun h => outside (pointSlice c 128 (by decide) h)
    · exact fun h => outside (pointSlice c 0 (by decide) h)

private theorem ChildResult.workspace {base : Word} {s out : State} {isAdd : Bool} {events}
    (run : ChildResult s out isAdd) (path : LinkedExecution (image base) s events out)
    (c : RoundWorkspace base s) : RoundWorkspace base out :=
  c.transport path run.sp (fun p member =>
    run.outsideRound c p (fun h => c.coefficientDisjoint p ⟨h, member⟩))

private theorem getScalar {s : State} (c : ScalarInput s) (i : Fin 256)
    (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val) :
    s.mem.canRead (scalarAddress s) 1 = true := by
  have shiftAmount : ∀ k : Fin 256, BitVec.ofNat 64 k.val >>> 3 = BitVec.ofNat 64 (k.val / 8) :=
    by decide +kernel
  unfold scalarAddress
  rw [index, shiftAmount]
  exact c.read _ (caller_region_contains_offset _ c.valid _ (by change i.val / 8 < 32; have := i.isLt; omega))

private theorem selectorInput {base : Word} {s : State} (c : RoundWorkspace base s)
    (read : s.mem.canRead (scalarAddress s) 1 = true) :
    SelectInput (maskReady s) (!scalarSelected s) := by
  have view := mulMask_effect s read
  refine ⟨?_, view.cursor, ?_, ?_, ?_, ?_⟩
  · change ((maskReady s).sp &&& 15#64 == 0#64) = true
    rw [view.stack]
    exact c.aligned
  · rw [view.mask]
    cases scalarSelected s <;> rfl
  · intro j
    rw [view.mem, view.stack]
    have atWord : s.sp + wordOffset j.val = (roundStack s).base + BitVec.ofNat 64 (736 + 8 * j.val) := by
      unfold roundStack wordOffset
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [atWord]
    exact caller_region_read _ _ (spaceFits c) c.read _ 8 (by change 736 + 8 * j.val + 8 ≤ 1120; have := j.isLt; omega)
  · intro j
    rw [view.mem, view.stack]
    have atWord : s.sp + (wordOffset j.val + 128#64) =
        (roundStack s).base + BitVec.ofNat 64 (864 + 8 * j.val) := by
      unfold roundStack wordOffset
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [atWord]
    exact caller_region_read _ _ (spaceFits c) c.read _ 8 (by change 864 + 8 * j.val + 8 ≤ 1120; have := j.isLt; omega)
  · intro j
    rw [view.mem, view.stack]
    have atWord : s.sp + wordOffset j.val = (roundStack s).base + BitVec.ofNat 64 (736 + 8 * j.val) := by
      unfold roundStack wordOffset
      simp only [BitVec.ofNat_add, ← BitVec.add_assoc]
      bv_omega
    rw [atWord]
    exact caller_region_write _ _ (spaceFits c) c.write _ 8 (by change 736 + 8 * j.val + 8 ≤ 1120; have := j.isLt; omega)

private theorem keepScalar {s out : State} (c : ScalarInput s)
    (reg : out.readReg64 .x20 = s.readReg64 .x20)
    (frame : ∀ p, ¬(roundStack s).Contains p → out.mem.cells p = s.mem.cells p) :
    scalarAt out (out.readReg64 .x20) = scalarAt s (s.readReg64 .x20) := by
  rw [reg]
  apply Vector.ext
  intro k hk
  simp only [scalarAt, Vector.getElem_ofFn]
  apply congrArg UInt8.ofBitVec
  apply read8_of_cell
  apply frame
  intro h
  exact c.disjoint _ ⟨h, caller_region_contains_offset _ c.valid k hk⟩

structure RoundResult (base : Word) (s out : State) (i : Fin 256) : Prop where
  pc : out.pc = base + if 0 < i.val then 208 else 312
  live : out.status = .Running
  stack : out.sp = s.sp
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  result : out.readReg64 .x19 = s.readReg64 .x19
  index : out.readReg64 .x21 = BitVec.ofNat 64 i.val - 1#64
  point : pointAt out (out.sp + 256#64) = pointAt s (s.sp + 256#64)
  workspace : RoundWorkspace base out
  outside : ∀ p, ¬(roundStack s).Contains p → out.mem.cells p = s.mem.cells p

def RoundTrace (base : Word) (s : State) (i : Fin 256) (events : List InstructionObservation) : Prop :=
  s.pc = base + 208#64 ∧ s.readReg64 .x21 = BitVec.ofNat 64 i.val ∧
  ∃ (d a : State) (dbl : DoubleCall base) (add : AddCall base) (first middle : List InstructionObservation),
    dbl.cpu = doubleEntered s ∧ add.cpu = addEntered d ∧
    ChildResult s d false ∧ ChildResult d a true ∧
    DoubleRoundPath base s d dbl first ∧ AddRoundPath base d a add middle ∧
    events = first ++ (middle ++ suffixEvents base a i)

set_option maxHeartbeats 1800000 in
theorem roundReplay {base : Word} {s : State} {i : Fin 256}
    (pc : s.pc = base + 208#64) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) (index : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (workspace : RoundWorkspace base s) (input : ScalarInput s)
    {point : PointBytes} {scalar : ScalarBytes} {good : WellFormed point}
    (scalarKnown : scalarAt s (s.readReg64 .x20) = scalar)
    (pointKnown : pointAt s (s.sp + 256#64) = point)
    (previous : Prefix scalar point (pointAt s s.sp) good (255 - i.val)) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 3311 ∧
      RoundResult base s out i ∧ Prefix scalar point (pointAt out out.sp) good (256 - i.val) ∧
      RoundTrace base s i events := by
  obtain ⟨dbl, dblEnter⟩ := admitsDouble workspace pc live previous.choose
  obtain ⟨d, de, dp, dn, dr, dblTrace⟩ := doublePath pc text live dbl dblEnter
  have dpc : d.pc = base + 220#64 := by rw [dr.pc, pc, BitVec.add_assoc]; rfl
  have dw := dr.workspace dp workspace
  have doubled : WellFormed (pointAt d (d.sp + 128#64)) := by rw [dr.sp]; exact dr.valid
  have dPoint := keepsInputFromDouble workspace.low workspace.high dr pointKnown
  obtain ⟨add, addEnter⟩ := admitsAdd dw dpc dr.status doubled (dPoint.symm ▸ good)
  obtain ⟨a, ae, ap, an, ar, addTrace⟩ := addPath dpc (dp.keeps_code text) dr.status add addEnter
  have apc : a.pc = base + 236#64 := by rw [ar.pc, dpc, BitVec.add_assoc]; rfl
  have asp : a.sp = s.sp := ar.sp.trans dr.sp
  have ai : a.readReg64 .x21 = BitVec.ofNat 64 i.val :=
    (ar.regs ⟨4, by decide⟩ (by decide)).trans ((dr.regs ⟨4, by decide⟩ (by decide)).trans index)
  have ascalar : a.readReg64 .x20 = s.readReg64 .x20 :=
    (ar.regs ⟨3, by decide⟩ (by decide)).trans (dr.regs ⟨3, by decide⟩ (by decide))
  have aresult : a.readReg64 .x19 = s.readReg64 .x19 :=
    (ar.regs ⟨2, by decide⟩ (by decide)).trans (dr.regs ⟨2, by decide⟩ (by decide))
  have aw := ar.workspace ap dw
  have ainput := input.transport (dp.append ap) asp ascalar
  have read := getScalar ainput i ai
  have ready := selectorInput aw read
  obtain ⟨se, spath, sn, suffixTrace⟩ := suffixReplay apc (ap.keeps_code (dp.keeps_code text)) ar.status read ready i ai
  obtain ⟨outStack, outIndex, picked⟩ := localRound i ai read ready
  let out := afterMulLatch (selectPrefix (maskReady a) 16)
  have sf := suffixFrame (s := a) (by have := aw.high; omega) read ready i ai
  have suffixOutside (p : Word) (outside : ¬(roundStack a).Contains p) :
      out.mem.cells p = a.mem.cells p :=
    sf.outside p (fun h => outside (pointSlice aw 0 (by decide) (by simpa using h)))
  have outro := aw.transport spath outStack (fun p hp =>
    suffixOutside p (fun h => aw.coefficientDisjoint p ⟨h, hp⟩))
  have aFrame (p : Word) (outside : ¬(roundStack s).Contains p) : a.mem.cells p = s.mem.cells p := by
    refine (ar.outsideRound dw p ?_).trans (dr.outsideRound workspace p outside)
    simpa only [roundStack, dr.sp] using outside
  have aPoint : pointAt a (a.sp + 256#64) = point := by
    rw [ar.sp, ← dPoint]
    apply keepPoint
    intro j
    let p := d.sp + 256#64 + BitVec.ofNat 64 j.val
    have inside : (⟨d.sp + 256#64, 128⟩ : Region).Contains p :=
      caller_region_contains_offset _ (fitsPoint dw 256 (by decide)) j.val j.isLt
    apply ar.outside
    · exact fun h => stackPointSeparate dw 256 736 (by decide) (by decide) p ⟨h, inside⟩
    · exact fun h => pointSeparate dw 0 256 (by decide) (by decide) p ⟨h, inside⟩
  have nextPoint : pointAt out (out.sp + 256#64) = point := by
    rw [outStack, ← aPoint]
    apply keepPoint
    intro j
    let p := a.sp + 256#64 + BitVec.ofNat 64 j.val
    have inside : (⟨a.sp + 256#64, 128⟩ : Region).Contains p :=
      caller_region_contains_offset _ (fitsPoint aw 256 (by decide)) j.val j.isLt
    exact sf.outside p (fun h => pointSeparate aw 0 256 (by decide) (by decide) p
      ⟨by simpa using h, inside⟩)
  have bound : (de ++ (ae ++ se)).length ≤ 3311 := by
    rw [List.length_append, List.length_append, sn]
    omega
  refine ⟨out, _, dp.append (ap.append spath), bound,
    ⟨?_, sf.running.trans ar.status, outStack.trans asp, sf.scalar.trans ascalar,
      sf.result.trans aresult, outIndex, nextPoint.trans pointKnown.symm, outro, ?_⟩, ?_,
    ⟨pc, index, d, a, dbl, add, de, ae, dblEnter, addEnter, dr, ar, dblTrace, addTrace, by rw [suffixTrace]⟩⟩
  · rw [sf.pc, apc]
    split <;> bv_omega
  · intro p notIn
    refine (suffixOutside p ?_).trans (aFrame p notIn)
    simpa only [roundStack, asp] using notIn
  · obtain ⟨dblCoords, addCoords⟩ := childCoordinates workspace.low workspace.high dr ar pointKnown
    have next := prefix_next (processed := 255 - i.val) (by omega) previous dblCoords addCoords
    rw [show 255 - (255 - i.val) = i.val by omega] at next
    rw [keepScalar input ascalar aFrame, scalarKnown] at picked
    rw [picked, show 256 - i.val = 255 - i.val + 1 by omega]
    exact next

structure LoopResult (base : Word) (s out : State) : Prop where
  exit : out.pc = base + 312#64
  live : out.status = .Running
  stack : out.sp = s.sp
  result : out.readReg64 .x19 = s.readReg64 .x19
  scalar : out.readReg64 .x20 = s.readReg64 .x20
  workspace : RoundWorkspace base out
  outside : ∀ p, ¬(roundStack s).Contains p → out.mem.cells p = s.mem.cells p

inductive LoopTrace (base : Word) : Nat → State → State → List InstructionObservation → Prop where
  | done (s : State) : LoopTrace base 0 s s []
  | step {n : Nat} {s t out : State} {first rest : List InstructionObservation}
      (i : Fin 256) (index : i.val = n)
      (effect : RoundResult base s t i) (seen : RoundTrace base s i first)
      (tail : LoopTrace base n t out rest) : LoopTrace base (n + 1) s out (first ++ rest)

private theorem remainingWord (remaining : Nat) (positive : 0 < remaining) :
    BitVec.ofNat 64 (remaining - 1) = BitVec.ofNat 64 remaining - 1#64 := by
  have h : remaining - 1 + 1 = remaining := by omega
  have eq := congrArg (BitVec.ofNat 64) h
  rw [BitVec.ofNat_add] at eq
  bv_omega

set_option maxHeartbeats 1800000 in
theorem loopReplay {base : Word} {s : State} (remaining : Nat) (width : remaining ≤ 256)
    (pc : s.pc = base + if remaining = 0 then 312 else 208)
    (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) (index : s.readReg64 .x21 = BitVec.ofNat 64 remaining - 1#64)
    (workspace : RoundWorkspace base s) (input : ScalarInput s)
    {point : PointBytes} {scalar : ScalarBytes} {good : WellFormed point}
    (scalarKnown : scalarAt s (s.readReg64 .x20) = scalar)
    (pointKnown : pointAt s (s.sp + 256#64) = point)
    (previous : Prefix scalar point (pointAt s s.sp) good (256 - remaining)) :
    ∃ out events, LinkedExecution (image base) s events out ∧ events.length ≤ 3311 * remaining ∧
      LoopResult base s out ∧ Result scalar point (pointAt out out.sp) good ∧
      LoopTrace base remaining s out events := by
  induction remaining generalizing s with
  | zero =>
    exact ⟨s, [], .nil _ live, by simp, ⟨by simpa using pc, live, rfl, rfl, rfl, workspace,
      fun _ _ => rfl⟩, prefix_complete (by simpa only [Nat.sub_zero] using previous), .done s⟩
  | succ n ih =>
    let i : Fin 256 := ⟨n, by omega⟩
    have rpc : s.pc = base + 208#64 := by simpa using pc
    have ridx : s.readReg64 .x21 = BitVec.ofNat 64 i.val := by
      rw [index, ← remainingWord _ (by omega)]
      rfl
    have stepPrefix : Prefix scalar point (pointAt s s.sp) good (255 - i.val) := by
      rw [show 255 - i.val = 256 - (n + 1) by dsimp [i]; omega]
      exact previous
    obtain ⟨t, te, tp, tn, tr, post, trace⟩ :=
      roundReplay rpc text live ridx workspace input scalarKnown pointKnown stepPrefix
    have nextPC : t.pc = base + if n = 0 then 312 else 208 := by
      rw [tr.pc]
      change base + (if 0 < n then 208#64 else 312#64) = _
      cases n <;> rfl
    have field := input.transport tp tr.stack tr.scalar
    have nextScalar := (keepScalar input tr.scalar tr.outside).trans scalarKnown
    have nextPoint := tr.point.trans pointKnown
    obtain ⟨out, oe, op, on, or, result, rest⟩ := ih (by omega) nextPC (tp.keeps_code text)
      tr.live tr.index tr.workspace field nextScalar nextPoint post
    refine ⟨out, te ++ oe, tp.append op, ?_,
      ⟨or.exit, or.live, or.stack.trans tr.stack, or.result.trans tr.result, or.scalar.trans tr.scalar,
        or.workspace, ?_⟩, result, .step i rfl tr trace rest⟩
    · rw [List.length_append, Nat.mul_succ]
      omega
    · intro p hp
      refine (or.outside p ?_).trans (tr.outside p hp)
      simpa only [roundStack, tr.stack] using hp

#print axioms loopReplay


end Crypto.Ed25519.PointMul.ARM64
