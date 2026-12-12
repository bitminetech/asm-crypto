import Proofs.Ed25519PointDecode.RISCV64SignControl

namespace Crypto.Ed25519.PointDecode.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.Poly1305.RISCV64 (execute dataEvents)
open Crypto.Ed25519.PublicKey.RISCV64 (BorrowedSailTrace)
open Crypto.Ed25519.FePow.RISCV64 (fieldAt)
open Crypto.Ed25519.PointEncode.RISCV64 (heldField)
open PointEncode (Encoding)

def negateParts : List Part := [.field ⟨20, by decide⟩, .field ⟨21, by decide⟩]

def signParts (bit : Nat) (x : Encoding) : List Part :=
  signControlParts bit x ++ if chooseSign bit x = some true then negateParts else []

structure SignedRoot (base : Addr) (scope : BorrowScope) (s out : CPU)
    (x : Option Encoding) (events : List (List Access)) (original : CPU) (parts : List Part) : Prop where
  sail : BorrowedSailTrace scope.protected s events out
  observed : PublicTrace base original parts events
  count : events.length ≤ 2 * fieldStageBound + 64
  pc : out.pc = base + (if x.isSome then 474#64 else 556#64)
  context : PrefixContext base scope out
  stack : out.reg 2#5 = s.reg 2#5
  output : out.reg 8#5 = s.reg 8#5
  sign : out.reg 9#5 = s.reg 9#5
  value : ∀ a, x = some a → fieldAt out (localField out 96).base = a
  keeps : ∀ p, ¬(localField s 96).Contains p → ¬(localField s 160).Contains p →
    ¬(powerScratch s).Contains p → out.mem.cells p = s.mem.cells p

set_option maxRecDepth 16000 in
theorem negateSail {base : Addr} {root : BorrowScope} {s original : CPU} {x : Encoding}
    (context : PrefixContext base root s) (pc : s.pc = base + 456#64)
    (value : fieldAt s (localField s 96).base = x)
    (zero : fieldAt s (localField s 288).base = PointDecode.zero) (frame : s.reg 2#5 = localStack original) :
    ∃ out events, SignedRoot base root s out (some (freeze (sub PointDecode.zero x))) events original negateParts ∧
      events.length ≤ 2 * fieldStageBound := by
  let subtract : Fin candidateStages.size := ⟨20, by decide⟩
  let canonical : Fin candidateStages.size := ⟨21, by decide⟩
  have subSite : s.pc = base + BitVec.ofNat 64 (stageAt subtract).startPC := pc
  have localSub : LocalStage subtract := by decide
  have localFreeze : LocalStage canonical := by decide
  let subArgs := prefixArguments subtract localSub context.placement subSite
  obtain ⟨loose, subEvents, negative⟩ := runSubtractPrefix (i := subtract) rfl subArgs subSite
    (stagePC_even context.placement.baseAligned subSite) context.wrapper context.rights context.rootRAM
    (childText subArgs context.subtraction) context.separateSub
  have neg : fieldAt loose (localField loose 160).base = sub PointDecode.zero x := by
    have raw := negative.value
    obtain ⟨a, b, d⟩ := stage_input_binding base s subtract subSite
    change (childEntry s subtract).reg 10#5 = (localField s 288).base at a
    change (childEntry s subtract).reg 11#5 = (localField s 96).base at b
    have target : destination (childEntry s subtract) (stageAt subtract).call = (localField s 160).base :=
      stage_destination subSite
    change fieldAt loose (destination (childEntry s subtract) (stageAt subtract).call) =
      sub (fieldAt s ((childEntry s subtract).reg 10#5)) (fieldAt s ((childEntry s subtract).reg 11#5)) at raw
    rw [a, b, zero, value, target] at raw
    have same : (localField loose 160).base = (localField s 160).base := by simp only [localField, negative.sp]
    exact (congrArg (fieldAt loose) same).trans raw
  have looseContext := context.follow negative.sail negative.sp
  have freezeSite : loose.pc = base + BitVec.ofNat 64 (stageAt canonical).startPC := negative.pc
  let freezeArgs := prefixArguments canonical localFreeze looseContext.placement freezeSite
  obtain ⟨out, freezeEvents, frozen⟩ := runFreezePrefix (i := canonical) rfl freezeArgs freezeSite
    (stagePC_even looseContext.placement.baseAligned freezeSite) looseContext.wrapper looseContext.rights
    looseContext.rootRAM (childText freezeArgs looseContext.freeze) looseContext.separateFreeze
  have result : fieldAt out (localField out 96).base = freeze (sub PointDecode.zero x) := by
    have raw := frozen.value
    obtain ⟨a, _, _⟩ := stage_input_binding base loose canonical freezeSite
    change (childEntry loose canonical).reg 10#5 = (localField loose 160).base at a
    have target : destination (childEntry loose canonical) (stageAt canonical).call = (localField loose 96).base :=
      stage_destination freezeSite
    change fieldAt out (destination (childEntry loose canonical) (stageAt canonical).call) =
      freeze (fieldAt loose ((childEntry loose canonical).reg 10#5)) at raw
    rw [a, neg, target] at raw
    have same : (localField out 96).base = (localField loose 96).base := by simp only [localField, frozen.sp]
    exact (congrArg (fieldAt out) same).trans raw
  have length : (subEvents ++ freezeEvents).length ≤ 2 * fieldStageBound := by
    simp only [List.length_append]
    have a := negative.count
    have b := frozen.count
    omega
  have actual := (PublicTrace.single (PublicPart.localField (off := 32) negative.observed frame
    (by decide) (by decide) (by decide))).append (PublicTrace.single
      (PublicPart.localField (off := 32) frozen.observed (negative.sp.trans frame) (by decide) (by decide) (by decide)))
  refine ⟨out, subEvents ++ freezeEvents, ⟨negative.sail.append frozen.sail, actual, Nat.le_trans length (by omega), frozen.pc,
    looseContext.follow frozen.sail frozen.sp, frozen.sp.trans negative.sp, frozen.output.trans negative.output,
    frozen.sign.trans negative.sign, ?_, ?_⟩, length⟩
  · intro a h
    rw [← Option.some.inj h]
    exact result
  · intro p rootSlot looseSlot nested
    have looseFrame : ¬(powerScratch loose).Contains p := by simpa only [powerScratch, negative.sp] using nested
    have frozenTarget : ¬(Crypto.X25519.Add.fieldRegion
      (destination (childEntry loose canonical) (stageAt canonical).call)).Contains p := by
      rw [stage_destination freezeSite]
      change ¬(localField loose 96).Contains p
      simpa only [localField, negative.sp] using rootSlot
    have negTarget : ¬(Crypto.X25519.Add.fieldRegion
      (destination (childEntry s subtract) (stageAt subtract).call)).Contains p := by
      rw [stage_destination subSite]
      exact looseSlot
    exact (frozen.keeps p frozenTarget looseFrame).trans (negative.keeps p negTarget nested)

set_option maxRecDepth 16000 in
theorem signRootSail {base : Addr} {root : BorrowScope} {s original : CPU} {x : Encoding} {bit : Nat}
    (ctx : PrefixContext base root s) (pc : s.pc = base + 420#64)
    (payload : fieldAt s (localField s 96).base = x)
    (sgn : (s.reg 9#5).toNat = bit) (binary : bit ≤ 1)
    (zero : fieldAt s (localField s 288).base = PointDecode.zero)
    (nonzeroData : ∀ a ∈ dataEvents checkNonzero s, a.permitted s.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (parityData : ∀ state, state.mem = s.mem → state.reg 2#5 = s.reg 2#5 →
      ∀ a ∈ dataEvents checkParity state, a.permitted state.mem = true ∧ RAMWindow a.span.1 a.span.2)
    (frame : s.reg 2#5 = localStack original) :
    ∃ out events, SignedRoot base root s out (signCalls bit x) events original (signParts bit x) := by
  obtain ⟨edge, edgeEvents, branch⟩ := signControlSail ctx pc payload sgn binary nonzeroData parityData frame
  have reference := chooseSign_reference bit x
  have followed := ctx.follow branch.sail branch.stack
  have same (off : Nat) :
      fieldAt edge (localField edge off).base = fieldAt s (localField s off).base := by
    simp only [localField, branch.stack, fieldAt_memory branch.mem]
  cases choice : chooseSign bit x with
  | none =>
    have ref := reference
    rw [choice] at ref
    rw [← ref]
    have dest : edge.pc = base + 556#64 := by rw [branch.pc, choice]; rfl
    refine ⟨edge, edgeEvents, branch.sail, ?_, Nat.le_trans branch.count (by omega), dest, followed, branch.stack, branch.output, branch.sign,
      (fun _ impossible => by cases impossible), fun p _ _ _ => congrArg (·.cells p) branch.mem⟩
    simpa only [signParts, choice, reduceCtorEq, if_false, List.append_nil] using branch.observed
  | some negate =>
    cases negate with
    | false =>
      have ref : some x = signCalls bit x := by simpa only [choice] using reference
      rw [← ref]
      have dest : edge.pc = base + 474#64 := by rw [branch.pc, choice]; rfl
      refine ⟨edge, edgeEvents, branch.sail, ?_, Nat.le_trans branch.count (by omega), dest, followed, branch.stack, branch.output, branch.sign, ?_,
        fun p _ _ _ => congrArg (·.cells p) branch.mem⟩
      · simpa only [signParts, choice, Option.some.injEq, Bool.false_eq_true, if_false, List.append_nil] using branch.observed
      · intro a equal
        rw [← Option.some.inj equal]
        exact (same 96).trans payload
    | true =>
      have dest : edge.pc = base + 456#64 := by rw [branch.pc, choice]; rfl
      have ref : some (freeze (sub PointDecode.zero x)) = signCalls bit x := by simpa only [choice] using reference
      obtain ⟨out, events, corrected, count⟩ := negateSail followed dest ((same 96).trans payload) ((same 288).trans zero) (branch.stack.trans frame)
      rw [← ref]
      refine ⟨out, edgeEvents ++ events, branch.sail.append corrected.sail, ?_, ?_, corrected.pc, corrected.context,
        corrected.stack.trans branch.stack, corrected.output.trans branch.output, corrected.sign.trans branch.sign,
        corrected.value, ?_⟩
      · simpa only [signParts, choice, if_pos rfl] using branch.observed.append corrected.observed
      · simp only [List.length_append]
        have a := branch.count
        omega
      intro p rootSlot looseSlot nested
      have a : ¬(localField edge 96).Contains p := by simpa only [localField, branch.stack] using rootSlot
      have b : ¬(localField edge 160).Contains p := by simpa only [localField, branch.stack] using looseSlot
      have c : ¬(powerScratch edge).Contains p := by simpa only [powerScratch, branch.stack] using nested
      exact (corrected.keeps p a b c).trans (congrArg (·.cells p) branch.mem)

end Crypto.Ed25519.PointDecode.RISCV64
