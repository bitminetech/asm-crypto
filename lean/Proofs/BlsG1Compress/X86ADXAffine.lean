import Proofs.BlsG1Compress.X86ADXAffineMemory

namespace Crypto.BlsG1Compress.X86_64.ADX

local instance AffineADXProfile : Crypto.BlsG1Affine.X86_64.FeatureProfile := ⟨true⟩

set_option maxRecDepth 20000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event savedReg)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFp2SignBit.X86_64.StandardCall (childAuthority child_scoped)
open Crypto.BlsFpNeg (ofLE_words)
open Crypto.BlsFpMul.X86_64 (readLimbs)

local notation "AffineInv" => Crypto.BlsG1Affine.X86_64.Invocation
local notation "affLayout" => Crypto.BlsG1Affine.X86_64.layout
local notation "affInput" => Crypto.BlsG1Affine.X86_64.inputArea
local notation "affOutput" => Crypto.BlsG1Affine.X86_64.outputArea
local notation "affFrame" => Crypto.BlsG1Affine.X86_64.frame
local notation "affIncoming" => Crypto.BlsG1Affine.X86_64.incoming
local notation "affScope" => Crypto.BlsG1Affine.X86_64.scope

theorem affine_entered {base : Val} (c : Invocation base) :
    Entered base .affine (headEnd c.cpu) (affineEntry c.cpu) :=
  enter_effect .affine base _ (head_effect c).1.pc (head_effect c).1.live (c.childCanonical .affine)

theorem affine_args {base : Val} (c : Invocation base) :
    affInput (affineEntry c.cpu) = input c.cpu ∧ affOutput (affineEntry c.cpu) = affineArea c.cpu ∧
    stack (affineEntry c.cpu) = stack c.cpu - 176#64 := by
  have en := affine_entered c
  have cur := (head_effect c).1
  refine ⟨?_, ?_, ?_⟩
  · change (⟨(affineEntry c.cpu).regs.get .rdi, 144⟩ : Region) = _
    rw [en.first]
    change (⟨(headEnd c.cpu).regs.get .rbx, 144⟩ : Region) = _
    rw [cur.input]
    rfl
  · change (⟨(affineEntry c.cpu).regs.get .rsi, 96⟩ : Region) = _
    rw [en.second, Callee.second, affine_area_eq]
    exact congrArg (fun address => (⟨address, 96⟩ : Region)) cur.stack
  · rw [stack, en.stack, show (headEnd c.cpu).regs.get .rsp = _ from cur.stack, BitVec.sub_sub]
    rfl

theorem affine_regions {base : Val} (c : Invocation base) :
    affFrame (affineEntry c.cpu) = regionSlice (frame c.cpu) 0 1208 ∧
    affIncoming (affineEntry c.cpu) = nestedLink c.cpu := by
  have sp := (affine_args c).2.2
  constructor
  · change (⟨stack (affineEntry c.cpu) - 1208#64, 1208⟩ : Region) = _
    rw [sp, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl
  · change (⟨stack (affineEntry c.cpu), 8⟩ : Region) = _
    rw [sp, nested_link_eq]

private theorem restricted_exec {a : Authority} {scope : BorrowScope} {p : Val}
    (right : a.executable p) (held : scope.protected p) : (childAuthority a scope).executable p := ⟨right, held⟩

private theorem input_reduced {base : Val} (c : Invocation base) (ctx : Readonly base c.cpu (affineEntry c.cpu))
    (i : Fin 3) : Crypto.BlsG1Affine.reduced (Crypto.BlsG1Affine.X86_64.read (affLayout (affineEntry c.cpu))
      (affineEntry c.cpu).mem (.input i)) := by
  have src : (affineEntry c.cpu).regs.get .rdi = (input c.cpu).base :=
    congrArg Region.base (affine_args c).1
  have coherent := affine_point c ctx src
  have canonical := coherent ▸ c.canonical
  fin_cases i
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.X86_64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using canonical.1
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.X86_64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using canonical.2.1
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.X86_64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using canonical.2.2

set_option maxRecDepth 20000 in
set_option maxHeartbeats 9000000 in
private noncomputable def affineResources {base : Val} (c : Invocation base) {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (affineEntry c.cpu)) :
    { child : AffineInv (Callee.affine.base base) // child.cpu = affineEntry c.cpu ∧
      child.authority = childAuthority c.authority (affScope (affineEntry c.cpu)) } := by
  let t := affineEntry c.cpu
  have en := affine_entered c
  have src := (affine_args c).1
  have dst := (affine_args c).2.1
  have stackAt := (affine_args c).2.2
  have localFrame := (affine_regions c).1
  have linkFrame := (affine_regions c).2
  have ctx := keeps_readonly c run
  have constants := constants_stable c ctx en.pc
  have inverse : Crypto.BlsG1Affine.X86_64.inverseBase t = inverseAddress base := by
    unfold Crypto.BlsG1Affine.X86_64.inverseBase inverseAddress
    exact congrArg (· + BitVec.ofInt 64 Crypto.BlsG1Affine.x86InverseDelta) en.pc
  have outInside (p : Val) (held : (affOutput t).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at held
    exact regionSlice_inside _ 1216 96 (frame_valid c) (by change 1216 + 96 ≤ 1384; decide) p held
  have localInside (p : Val) (held : (affFrame t).Contains p) : (frame c.cpu).Contains p := by
    rw [localFrame] at held
    exact regionSlice_inside _ 0 1208 (frame_valid c) (by change 0 + 1208 ≤ 1384; decide) p held
  have linkInside (p : Val) (held : (affIncoming t).Contains p) : (frame c.cpu).Contains p := by
    rw [linkFrame] at held
    exact regionSlice_inside _ 1208 8 (frame_valid c) (by change 1208 + 8 ≤ 1384; decide) p held
  have onlyFrame (p : Val) (held : (affScope t).exclusive p) : (frame c.cpu).Contains p :=
    held.elim (outInside p) (localInside p)
  have natStack : (stack t).toNat + 176 = (stack c.cpu).toNat := by
    rw [stackAt]
    exact frame_base_end _ 176 (by have := c.stackAvailable; omega)
  have natOutput : ((affOutput t).base).toNat + 168 = (stack c.cpu).toNat := by
    rw [dst, affine_area_eq]
    exact frame_base_end _ 168 (by have := c.stackAvailable; omega)
  have rwx (p : Val) (right : (childAuthority c.authority (affScope t)).executable p) :
      ¬(childAuthority c.authority (affScope t)).writable p :=
    fun w => (c.codeRights .wrapper).separate p right.1 w.1
  have child_code (i : Crypto.BlsG1Affine.X86_64.Image) (n : Nat) (fit : n < Crypto.Keccak256.byteLength i.bytes) :
      (affScope t).protected (i.address t + BitVec.ofNat 64 n) := by
    have valid : (i.region t).Valid := by cases i with
      | wrapper => exact c.validCode .affineWrapper
      | field r => exact c.validCode (.affineField r)
    exact .inl (.inl ⟨i, Crypto.ARM64.Imported.caller_region_contains_offset _ valid n fit⟩)
  refine ⟨{
    cpu := t
    authority := childAuthority c.authority (affScope t)
    pc := en.pc
    live := en.live
    codeLoaded := ?_
    codeRights := ?_
    codeValid := fun i => by cases i with
      | wrapper => exact c.validCode .affineWrapper
      | field r => exact c.validCode (.affineField r)
    permissions := child_scoped _ _
    wx := rwx
    stackAvailable := by change 1208 ≤ (stack t).toNat; have := c.stackAvailable; omega
    stackAligned := by change (stack t).toNat % 16 = 8; have := c.stackAlign; omega
    inputAligned := by rw [show (affLayout t).inputBase = (affInput t).base from rfl, src]; exact c.alignedInput
    outputAligned := by change (affOutput t).base.toNat % 8 = 0; have := c.stackAlign; omega
    inputValid := src.symm ▸ c.validInput
    outputValid := dst.symm ▸ regionSlice_valid _ 1216 96 (frame_valid c) (by change 1216 + 96 ≤ 1384; decide)
    incomingValid := linkFrame.symm ▸ regionSlice_valid _ 1208 8 (frame_valid c) (by change 1208 + 8 ≤ 1384; decide)
    poolValid := inverse.symm ▸ constants.modulusValid
    exponentValid := inverse.symm ▸ constants.exponentValid
    oneValid := inverse.symm ▸ constants.oneValid
    poolAligned := inverse.symm ▸ constants.modulusAligned
    exponentAligned := inverse.symm ▸ constants.exponentAligned
    inputOutput := fun p h => c.stackInput p ⟨outInside p h.2, src ▸ h.1⟩
    inputStack := fun p h => c.stackInput p ⟨localInside p h.2, src ▸ h.1⟩
    outputStack := ?_
    separated := ?_
    canonicalTarget := ?_
    canonicalLink := ?_
    returnCanonical := ?_
    readInput := fun p h => ⟨(c.readInput p (src ▸ h)).1, (c.readInput p (src ▸ h)).2, .inl (.inr (.inr (.inr h)))⟩
    readStack := fun p h => ⟨(c.readFrame p (localInside p h)).1, (c.readFrame p (localInside p h)).2, .inr (.inr h)⟩
    writeStack := fun p h => ⟨(c.writeFrame p (localInside p h)).1, (c.writeFrame p (localInside p h)).2, .inr h⟩
    writeOutput := fun p h => ⟨(c.writeFrame p (outInside p h)).1, (c.writeFrame p (outInside p h)).2, .inl h⟩
    readIncoming := fun p h => ⟨(c.readFrame p (linkInside p h)).1, (c.readFrame p (linkInside p h)).2, .inl (.inr (.inr (.inl h)))⟩
    readConstants := fun p h => ⟨(c.readConstants p (.inl h)).1, (c.readConstants p (.inl h)).2, .inl (.inr (.inl h))⟩
    exponentMatch := inverse.symm ▸ constants.exponentValue
    oneMatch := inverse.symm ▸ constants.oneValue
    poolMatch := inverse.symm ▸ constants.modulusValue
    inverseMatch := inverse.symm ▸ constants.inverseValue
    reduced := input_reduced c ctx }, rfl, rfl⟩
  · intro i
    have ready := run.keeps_code (c.codeRights (Image.affine i)) (c.loaded (Image.affine i))
    cases i <;> exact ready
  · intro i
    constructor
    · intro n fit
      have available : canonical (i.address t + BitVec.ofNat 64 n) = true ∧
          c.authority.executable (i.address t + BitVec.ofNat 64 n) := by
        have exactCode := (c.codeRights (Image.affine i)).code
        cases i <;> exact exactCode n fit
      exact ⟨available.1, restricted_exec available.2 (child_code i n fit)⟩
    · exact rwx
  · rw [dst, localFrame]
    intro p held
    exact regionSlices_disjoint _ 0 1208 1216 96 (frame_valid c) (by decide)
      (by change 1216 + 96 ≤ 1384; decide) p held.symm
  · intro p exclusive shared
    rcases shared with ⟨i, held⟩ | held | held | held
    · apply c.noCodeWrite p (.inr (onlyFrame p exclusive))
      exact ⟨Image.affine i, by cases i <;> exact held⟩
    · exact c.noConstantWrite p (.inr (onlyFrame p exclusive)) (.inl held)
    · rw [linkFrame] at held
      rcases exclusive with out | low
      · rw [dst] at out
        exact regionSlices_disjoint _ 1208 8 1216 96 (frame_valid c) (by decide)
          (by change 1216 + 96 ≤ 1384; decide) p ⟨held, out⟩
      · rw [localFrame] at low
        exact regionSlices_disjoint _ 0 1208 1208 8 (frame_valid c) (by decide)
          (by change 1208 + 8 ≤ 1384; decide) p ⟨low, held⟩
    · exact c.stackInput p ⟨onlyFrame p exclusive, src ▸ held⟩
  · intro stage present
    have inv := ((c.codeRights (.affineField .inverse)).code 0 (by decide +kernel)).1
    have mul := ((c.codeRights (.affineField .multiply)).code 0 (by decide +kernel)).1
    change canonical ((Crypto.BlsG1Affine.X86_64.fieldFamily t).address .inverse + 0#64) = true at inv
    change canonical ((Crypto.BlsG1Affine.X86_64.fieldFamily t).address .multiply + 0#64) = true at mul
    rw [BitVec.add_zero] at inv mul
    change canonical ((Crypto.BlsG1Affine.X86_64.fieldFamily t).address .inverse) = true at inv
    rw [Crypto.BlsG1Affine.X86_64.field_inverse_address, Crypto.BlsG1Affine.X86_64.inverseBase, en.pc] at inv
    rw [Crypto.BlsG1Affine.X86_64.field_multiply, en.pc] at mul
    rcases stage with ⟨site, off⟩
    change canonical (Callee.affine.base base + BitVec.ofInt 64 site.operation.x86Delta) = true
    cases kind : site.operation with
    | inverse operand =>
      simp only [Crypto.BlsG1Affine.Operation.x86Delta] at *
      exact inv
    | multiply lhs rhs =>
      simp only [Crypto.BlsG1Affine.Operation.x86Delta] at *
      exact mul
  · intro stage seen
    have small (pair : Crypto.BlsG1Affine.Site × Nat) (seen : pair ∈ Crypto.BlsG1Affine.X86_64.stages) :
        pair.2 + 5 < Crypto.Keccak256.byteLength Crypto.BlsG1Affine.x86Instructions := by
      have atAll : Crypto.BlsG1Affine.X86_64.stages.all (fun p => decide (p.2 + 5 <
          Crypto.Keccak256.byteLength Crypto.BlsG1Affine.x86Instructions)) = true := by decide +kernel
      exact of_decide_eq_true (List.all_eq_true.mp atAll _ seen)
    have back := ((c.codeRights .affineWrapper).code (stage.2 + 5) (small stage seen)).1
    change canonical (t.rip + BitVec.ofNat 64 (stage.2 + 5)) = true at back
    rw [en.pc] at back
    exact back
  · have address := link_read .affine c (head_effect c).1
    change canonical (t.mem.readSize .q (stack t)) = true
    rw [show t.mem.readSize .q (stack t) = Callee.affine.resume base from address]
    exact return_link_canonical .affine c

noncomputable def affineInvocation {base : Val} (c : Invocation base) {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (affineEntry c.cpu)) :
    AffineInv (Callee.affine.base base) := (affineResources c run).val

theorem affineInvocation_cpu {base : Val} (c : Invocation base) {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (affineEntry c.cpu)) :
    (affineInvocation c run).cpu = affineEntry c.cpu := (affineResources c run).property.1

theorem affineInvocation_authority {base : Val} (c : Invocation base) {events : List Event}
    (run : LinkedReplay (linked base (affineEntry c.cpu)) c.authority c.cpu events (affineEntry c.cpu)) :
    (affineInvocation c run).authority = childAuthority c.authority (affScope (affineEntry c.cpu)) :=
  (affineResources c run).property.2

end Crypto.BlsG1Compress.X86_64.ADX
