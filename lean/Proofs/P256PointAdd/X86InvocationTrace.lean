import Proofs.P256PointAdd.X86Invoke

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (scalar_access)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

private theorem wrapper_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Image.parent.observes s i = Crypto.Poly1305.X86_64.localAccesses s i :=
  (local_observations (wrapper_form supported) s).trans (scalar_access supported)

private theorem operand_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, size⟩ := i
  obtain ⟨⟨shape, form⟩, _⟩ := Option.isSome_iff_exists.mp supported
  change op = shape.op at form
  subst op
  cases shape <;> rfl

private theorem supported_operands {i : Instr} (supported : (wrapperShape i.op).isSome = true) :
    Crypto.X86_64.ScalarLeaf i := by
  obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp supported
  exact ⟨shape.val, shape.property⟩

private theorem data_defined {off : Nat} {ops : List Instr} (checked : checkPath off ops = true) (s : Cpu) :
    ∃ data, dataEvents ops s = some data := by
  induction ops generalizing off s with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    obtain ⟨here, now⟩ := Crypto.X86_64.scalar_accesses_defined i s (supported_operands supported)
    obtain ⟨there, next⟩ := ih checked.2 (X86.step i s)
    exact ⟨here ++ there, by rw [dataEvents, operand_access supported, now, next]; rfl⟩

theorem parent_public {off : Nat} {ops : List Instr} {s t : Cpu} (checked : checkPath off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (data : dataEvents ops s = dataEvents ops t) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing off s t with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    have form := supported_operands supported
    obtain ⟨left, seenS⟩ := Crypto.X86_64.scalar_accesses_defined i s form
    obtain ⟨right, seenT⟩ := Crypto.X86_64.scalar_accesses_defined i t form
    have shapeS := Crypto.X86_64.dataAccesses_forms i s form
    have shapeT := Crypto.X86_64.dataAccesses_forms i t form
    have length : left.length = right.length := by
      rw [seenS] at shapeS
      rw [seenT] at shapeT
      cases casesShape : Crypto.X86_64.accessForms i <;> simp_all
    obtain ⟨backS, tailS⟩ := data_defined checked.2 (X86.step i s)
    obtain ⟨backT, tailT⟩ := data_defined checked.2 (X86.step i t)
    have flattened : left ++ backS = right ++ backT := by
      simpa only [dataEvents, operand_access supported, seenS, seenT, tailS, tailT,
        Option.bind_some, Option.map_some, Option.some.injEq] using data
    obtain ⟨head, after⟩ := List.append_inj flattened length
    have here : (s.rip, i, (Image.parent.observes s i).getD []) =
        (t.rip, i, (Image.parent.observes t i).getD []) := by
      rw [wrapper_access supported, wrapper_access supported, operand_access supported, operand_access supported, seenS, seenT, pc, head]
    cases rest with
    | nil => exact congrArg (· :: []) here
    | cons j rest =>
      have beforeS := execute_live_before _ s liveS
      have beforeT := execute_live_before _ t liveT
      have afterS := execute_live_before (j :: rest) (X86.step i s) liveS
      have afterT := execute_live_before (j :: rest) (X86.step i t) liveT
      have straight : Crypto.X86_64.linear i = true := by simpa using checked.1.2
      have next : (X86.step i s).rip = (X86.step i t).rip := by
        rw [Crypto.X86_64.linear_pc form beforeS afterS straight, Crypto.X86_64.linear_pc form beforeT afterT straight, pc]
      exact congrArg₂ List.cons here (ih checked.2 next liveS liveT (by rw [tailS, tailT, after]))

structure SamePublic (s t : Cpu) : Prop where
  stack : s.regs.get .rsp = t.regs.get .rsp
  input : s.regs.get .rdi = t.regs.get .rdi
  second : s.regs.get .rsi = t.regs.get .rsi
  output : s.regs.get .rdx = t.regs.get .rdx
  returnAddress : s.mem.readSize .q (s.regs.get .rsp) = t.mem.readSize .q (t.regs.get .rsp)

theorem execute_pair {base : Val} {a b : Authority} (s t : Cpu) (p₁ p₂ q₁ q₂ : Point Montgomery)
    (c : Invocation base a s) (d : Invocation base b t) (same : SamePublic s t)
    (rawA : pointAt s (s.regs.get .rdi) = residues p₁) (secondA : pointAt s (s.regs.get .rsi) = residues p₂)
    (rawB : pointAt t (t.regs.get .rdi) = residues q₁) (secondB : pointAt t (t.regs.get .rsi) = residues q₂) :
    ∃ doneS doneT events, LinkedReplay (family base) a s events doneS ∧ LinkedReplay (family base) b t events doneT ∧
      Result s doneS p₁ p₂ ∧ Result t doneT q₁ q₂ := by
  obtain ⟨outA, grantsA, arithA, atOutputA, liveA, pathA, resultA⟩ := execute_invocation s p₁ p₂ c rawA secondA
  obtain ⟨outB, grantsB, arithB, atOutputB, liveB, pathB, resultB⟩ := execute_invocation t q₁ q₂ d rawB secondB
  obtain ⟨_, startA⟩ := prepare_invocation c
  obtain ⟨_, startB⟩ := prepare_invocation d
  have openA := open_frame_effect s c.live
  have openB := open_frame_effect t d.live
  have beginnings : s.rip = t.rip := c.pc.trans d.pc.symm
  have startingTrace : parentTrace (enter ++ setup) s = parentTrace (enter ++ setup) t := by
    apply parent_public wrapper_checked.1 beginnings openA.live openB.live
    rw [open_data s c.live, open_data t d.live, same.stack]
  have atInput : (openFrame s).rip = (openFrame t).rip := by rw [openA.pc, openB.pc, beginnings]
  have inputTrace : parentTrace copyInput (openFrame s) = parentTrace copyInput (openFrame t) := by
    apply parent_public wrapper_checked.2.1 atInput startA.copy.second.live startB.copy.second.live
    rw [copyInput, Crypto.Poly1305.X86_64.dataEvents_append, Crypto.Poly1305.X86_64.dataEvents_append]
    change (dataEvents copyFirst (openFrame s)).bind
        (fun x => (dataEvents copySecond (loadFirst s)).map (x ++ ·)) =
      (dataEvents copyFirst (openFrame t)).bind
        (fun x => (dataEvents copySecond (loadFirst t)).map (x ++ ·))
    have sameInput : inputRegion s = inputRegion t := by unfold inputRegion; rw [same.input]
    have sameSecond : secondRegion s = secondRegion t := by unfold secondRegion; rw [same.second]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    have one : dataEvents copyFirst (openFrame s) = dataEvents copyFirst (openFrame t) := by
      rw [← input_copy_shape, RCX.copy_data _ _ _ openA.live, RCX.copy_data _ _ _ openB.live,
        input_source s c.live, input_source t d.live, input_destination s c.live, input_destination t d.live,
        sameInput, sameStack]
    have two : dataEvents copySecond (loadFirst s) = dataEvents copySecond (loadFirst t) := by
      rw [← second_copy_shape, RCX.copy_data _ _ _ startA.copy.first.live, RCX.copy_data _ _ _ startB.copy.first.live,
        startA.copy.secondSource, startB.copy.secondSource, startA.copy.secondDestination,
        startB.copy.secondDestination, second_source s c.live, second_source t d.live,
        second_destination s c.live, second_destination t d.live, sameSecond, sameStack]
    rw [one, two]
  have publicFrame : PublicFrame (loadPoint s) (loadPoint t) :=
    ⟨by rw [startA.copy.second.pc, startB.copy.second.pc, startA.copy.first.pc, startB.copy.first.pc, atInput],
      startA.view.part.trans ((congrArg (· - 504#64) same.stack).trans startB.view.part.symm),
      startA.view.output.trans (same.output.trans startB.view.output.symm),
      startA.view.pool.trans startB.view.pool.symm, startA.view.curve.trans startB.view.curve.symm⟩
  have bodyTrace := arithmetic_trace_public publicFrame grantsA grantsB arithA arithB
  have geomA := output_geometry c startA.view arithA
  have geomB := output_geometry d startB.view arithB
  have storeA : RCX.Copied copyOut outA (storePoint outA) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) liveA geomA.validSource geomA.validDest geomA.apart
  have storeB : RCX.Copied copyOut outB (storePoint outB) 12 := by
    unfold storePoint
    rw [← output_copy_shape]
    exact RCX.copy_prefix _ _ _ (by decide) liveB geomB.validSource geomB.validDest geomB.apart
  have outputTrace : parentTrace copyOutput outA = parentTrace copyOutput outB := by
    apply parent_public wrapper_checked.2.2.1 (atOutputA.trans atOutputB.symm) storeA.live storeB.live
    rw [← output_copy_shape, RCX.copy_data _ _ _ liveA, RCX.copy_data _ _ _ liveB,
      output_source startA.view arithA, output_source startB.view arithB,
      output_destination startA.view arithA, output_destination startB.view arithB]
    have sameOutput : outputBuffer s = outputBuffer t := by unfold outputBuffer; rw [same.output]
    have sameStack : reserved s = reserved t := by unfold reserved; rw [same.stack]
    rw [sameOutput, sameStack]
  have returnPC : (storePoint outA).rip = (storePoint outB).rip := by rw [storeA.pc, storeB.pc, atOutputA, atOutputB]
  have returnSP : (storePoint outA).regs.get .rsp = (storePoint outB).regs.get .rsp :=
    (storeA.registers .rsp (by decide)).trans ((arithmetic_stack startA.view arithA).trans
      ((congrArg (· - 504#64) same.stack).trans
        ((storeB.registers .rsp (by decide)).trans (arithmetic_stack startB.view arithB)).symm))
  have returnTrace : parentTrace leave (storePoint outA) = parentTrace leave (storePoint outB) := by
    apply parent_public wrapper_checked.2.2.2 returnPC resultA.running resultB.running
    rw [close_data _ storeA.live, close_data _ storeB.live, returnSP]
  have transcript : invocationTrace s outA = invocationTrace t outB := by
    simp only [invocationTrace, startingTrace, inputTrace, bodyTrace, outputTrace, returnTrace]
  exact ⟨_, _, _, pathA, transcript.symm ▸ pathB, resultA, resultB⟩

end Crypto.P256.PointAdd.X86_64
