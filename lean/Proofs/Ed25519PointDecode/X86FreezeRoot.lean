import Proofs.Ed25519PointDecode.X86RootTests

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open EthLib.Base.ByteOrder (ofLE)
open PointEncode (Encoding)

theorem StageExecution.keepsProtected {base : Val} {c : Caller base} {s t : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (ran : StageExecution c s t i k events)
    {p : Val} (work : ¬(workSlice c 0 592).Contains p) (output : destinationSlot i = .result → ¬(callerOutput c.cpu).Contains p) :
    t.mem.read p = s.mem.read p := by
  have h := (validSlots i k).2.2.1
  have w := (validSlots i k).2.2.2.2.2.1
  have all : (workSlice c 0 592).Valid := Crypto.Ed25519.PointEncode.ARM64.slice_valid c.storageValid
    (by decide : 0 + 592 ≤ 648) (by decide)
  have cut (off n : Nat) : workSlice c off n =
      Crypto.Ed25519.PointEncode.ARM64.slice (workSlice c 0 592) off n := by
    simp [workSlice, Crypto.Ed25519.PointEncode.ARM64.slice]
  refine ran.frame p (fun hit => ?_) (fun hit => ?_)
  · generalize shape : destinationSlot i = dst at h w hit
    cases dst with
    | literal => contradiction
    | result => exact output shape (Slot.contains c .result h hit)
    | «local» off =>
      have sid : off % 32 = 0 ∧ off + 32 ≤ 352 := h
      exact work (Crypto.Ed25519.PointEncode.ARM64.slice_inside all
        (by omega : 240 + off + 32 ≤ 592) (by decide) p (cut (240 + off) 32 ▸ hit))
  · exact work (Crypto.Ed25519.PointEncode.ARM64.slice_inside all
      (by decide : 0 + 240 ≤ 592) (by decide) p (cut 0 240 ▸ hit))

theorem StageExecution.keepsSign {base : Val} {c : Caller base} {s t : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (ran : StageExecution c s t i k events) :
    t.regs.get .rbp = s.regs.get .rbp :=
  ran.saved ⟨1, by decide⟩

def correctionParts (corrected : Bool) : List Part :=
  if corrected then [.field ⟨18, by decide⟩ true, .control .corrected] else []

structure FrozenRoot {base : Val} (c : Caller base) (s out : Cpu) (seen : List Event)
    (root : Encoding) (parts : List Part) : Prop where
  path : NativePath base c.clipped s seen out
  observed : PublicTrace c parts seen
  bound : seen.length ≤ 2 * (childInstructionBound + 8) + 26
  placement : Placement base c out
  pc : out.rip = base + 819#64
  rootValue : slotValue c out (.local 96) = freeze root
  held : ∀ a, a.Valid → a.Readable = true → a ≠ .local 96 → a ≠ .local 160 → slotValue c out a = slotValue c s a
  sign : out.regs.get .rbp = s.regs.get .rbp
  memory : ∀ p, ¬(workSlice c 0 592).Contains p → out.mem.read p = s.mem.read p

theorem freezeSelected {base : Val} {c : Caller base} {s : Cpu} {root : Encoding} (k : Bool)
    (place : Placement base c s) (pc : s.rip = base + 806#64) (ptr : LiteralSelected s c k)
    (value : slotValue c s (.local (if k then 160 else 32)) = root)
    (bounded : ofLE (slotValue c s (.literal exponentOffset)) < 2^255) :
    ∃ out events, FrozenRoot c s out events root [.field ⟨19, by decide⟩ k] ∧ events.length ≤ childInstructionBound + 8 := by
  let i : Fin fieldStages.size := ⟨19, by decide⟩
  obtain ⟨out, events, stage⟩ := executeStage i place pc k (fun _ => ptr) bounded
  have bytes := stage.value
  change slotValue c out (.local 96) = freeze (slotValue c s (.local (if k then 160 else 32))) at bytes
  have trace := PublicTrace.single (PublicPart.fixedField i (by decide) pc stage)
  exact ⟨out, events, ⟨stage.path, trace, by have h := stage.bound; omega, stage.placement, stage.pc, bytes.trans (congrArg freeze value),
    (fun a valid read hx _ => stage.keepsSlot a valid read hx), stage.keepsSign, fun _ off => stage.keepsProtected off (by intro bad; cases bad)⟩, stage.bound⟩

theorem rootAfterTests {base : Val} {c : Caller base} {s : Cpu} {y raw : Encoding} {corrected : Bool}
    {start : Slot → Encoding} (st : PrefixState c s start 18) (initial : InitialValues start y) (choice : RISCV64.selectedRoot y = some (corrected, raw)) :
    ∃ out events, FrozenRoot c s out events raw
      (rootTestParts y ++ correctionParts corrected ++ [.field ⟨19, by decide⟩ corrected]) := by
  obtain ⟨mid, tests, ran⟩ := rootComparisons st.placement st.pc (st.candidate initial)
  have exit := ran.resume
  rw [choice] at exit
  have literals (off : Nat) (valid : (Slot.literal off).Valid) :
      slotValue c mid (.literal off) = literalValue off := by
    rw [slotValue_memory c ran.unchanged, st.values _ valid rfl, prefixLiteral]
    exact initial.holds _ (.literal off valid)
  have exponent : ofLE (slotValue c mid (.literal exponentOffset)) < 2^255 := by
    rw [literals exponentOffset (by decide)]
    decide +kernel
  have root := RISCV64.rootChoiceBytes choice
  have rootData : slotValue c mid (.local 32) = (candidateCalls y).root :=
    (slotValue_memory c ran.unchanged _).trans (st.candidate initial).root
  cases corrected with
  | false =>
    have exactRaw : slotValue c mid (.local 32) = raw := rootData.trans root.symm
    obtain ⟨out, events, frozen, freezeCount⟩ := freezeSelected false ran.place exit ran.selected exactRaw exponent
    exact ⟨out, _, ⟨ran.replay.append frozen.path, by simpa only [correctionParts, Bool.false_eq_true, if_false, List.append_nil] using ran.observed.append frozen.observed, by have h := ran.bound; rw [List.length_append]; omega, frozen.placement, frozen.pc, frozen.rootValue,
      (fun a valid read hx hy => (frozen.held a valid read hx hy).trans (slotValue_memory c ran.unchanged a)),
      frozen.sign.trans ran.sign, fun p off => (frozen.memory p off).trans
        (congrArg (fun m : Mem => m.read p) ran.unchanged)⟩⟩
  | true =>
    let i : Fin fieldStages.size := ⟨18, by decide⟩
    obtain ⟨fixed, correction, product⟩ := executeStage i ran.place exit true (by intro impossible; change 18 = 19 at impossible; omega) exponent
    have correctedBytes := product.value
    change slotValue c fixed (.local 160) = mul (slotValue c mid (.local 32))
      (slotValue c mid (.literal sqrtMinusOneOffset)) at correctedBytes
    rw [rootData, literals sqrtMinusOneOffset (by decide)] at correctedBytes
    have correctedRoot : slotValue c fixed (.local 160) = raw := correctedBytes.trans root.symm
    let pointer := run [selectRoot 160 8] fixed
    obtain ⟨pc, mem, live, stack, output, sign, reg⟩ := selectRoot_effect fixed product.placement.live 160 8
    obtain ⟨e, selected, selectCount, observed⟩ := ControlFragment.runBody .corrected (by decide) product.placement product.pc live
    have place : Placement base c pointer := product.placement.follow selected stack output live
    have selectedPC : pointer.rip = base + 806#64 := by
      rw [show pointer.rip = fixed.rip + 8#64 from pc, product.pc]
      change base + 798#64 + 8#64 = base + 806#64
      rw [BitVec.add_assoc]
      rfl
    have ptr : LiteralSelected pointer c true := by
      unfold LiteralSelected
      rw [localAddress_eq product.placement]
      exact reg
    have data : slotValue c pointer (.local 160) = raw := (slotValue_memory c mem _).trans correctedRoot
    have bounded : ofLE (slotValue c pointer (.literal exponentOffset)) < 2^255 := by
      rw [slotValue_memory c (show pointer.mem = fixed.mem from mem),
        product.keepsSlot (.literal exponentOffset) (by decide) rfl (by decide)]
      exact exponent
    obtain ⟨out, events, frozen, freezeCount⟩ := freezeSelected true place selectedPC ptr data bounded
    refine ⟨out, _, ⟨((ran.replay.append product.path).append selected).append frozen.path, ?_, ?_,
      frozen.placement, frozen.pc, frozen.rootValue, ?_, frozen.sign.trans (sign.trans (product.keepsSign.trans ran.sign)), ?_⟩⟩
    · have mul := PublicTrace.single (PublicPart.fixedField i (by decide) exit product)
      have select := PublicTrace.single (PublicPart.controlObserved .corrected product.placement product.pc live observed)
      simpa only [correctionParts, if_true, List.append_assoc] using
        ((ran.observed.append mul).append select).append frozen.observed
    · have h := ran.bound
      have p := product.bound
      change e.length = 1 at selectCount
      simp only [List.length_append]
      omega
    · intro a valid read hx hy
      exact (frozen.held a valid read hx hy).trans ((slotValue_memory c mem a).trans
        ((product.keepsSlot a valid read hy).trans (slotValue_memory c ran.unchanged a)))
    · intro p off
      exact (frozen.memory p off).trans ((congrArg (fun m : Mem => m.read p) mem).trans
        ((product.keepsProtected off (by intro bad; cases bad)).trans (congrArg (fun m : Mem => m.read p) ran.unchanged)))

end Crypto.Ed25519.PointDecode.X86_64
