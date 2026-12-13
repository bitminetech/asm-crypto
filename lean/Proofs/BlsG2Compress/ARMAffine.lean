import Proofs.BlsG2Compress.ARMHead
import Proofs.BlsG2Compress.ARMPlatform
import Proofs.BlsG2Affine.ARMPaired

namespace Crypto.BlsG2Compress.ARM64

open Arm64 (State)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp2Mul (read_field_agree)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.HMACSHA256 (frame_base_end regionSlice regionSlice_inside regionSlice_valid)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)

local notation "AffineInv" => Crypto.BlsG2Affine.ARM64.Invocation
local notation "affLayout" => Crypto.BlsG2Affine.ARM64.layout
local notation "affInput" => Crypto.BlsG2Affine.ARM64.inputArea
local notation "affOutput" => Crypto.BlsG2Affine.ARM64.outputArea
local notation "affFrame" => Crypto.BlsG2Affine.ARM64.frame
local notation "affScope" => Crypto.BlsG2Affine.ARM64.scope

theorem point_stable {base : Address} {origin s : State} (ctx : Context base origin s)
    (valid : (input origin).Valid) (arg : s.readReg64 .x0 = origin.readReg64 .x0) :
    Crypto.BlsG2Affine.ARM64.inputPoint s = point origin := by
  have coord (i : Fin 3) :
      Crypto.BlsFp6Neg.readFp2 s.mem (Crypto.BlsFp6Neg.coefficientRegion (input origin).base i).base =
        Crypto.BlsFp6Neg.readFp2 origin.mem (Crypto.BlsFp6Neg.coefficientRegion (input origin).base i).base := by
    apply Crypto.BlsFp6Neg.fp2_bytes_agree _ _ (Crypto.BlsFp6Neg.fp2_boundary valid i)
    intro p held
    exact ctx.inputs p (Crypto.BlsFp6Neg.coefficient_in_full valid i held)
  have x := congrArg Crypto.BlsFp2Add.Coefficients.bytes (coord 0)
  have y := congrArg Crypto.BlsFp2Add.Coefficients.bytes (coord 1)
  have z := congrArg Crypto.BlsFp2Add.Coefficients.bytes (coord 2)
  change Crypto.BlsG2Neg.Point.mk
    (Crypto.BlsFp6Neg.readFp2 s.mem (Crypto.BlsFp6Neg.coefficientRegion (s.readReg64 .x0) 0).base).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (Crypto.BlsFp6Neg.coefficientRegion (s.readReg64 .x0) 1).base).bytes
    (Crypto.BlsFp6Neg.readFp2 s.mem (Crypto.BlsFp6Neg.coefficientRegion (s.readReg64 .x0) 2).base).bytes = _
  rw [arg, show origin.readReg64 .x0 = (input origin).base from rfl, x, y, z]
  rfl

private theorem squared_stable {base : Address} {s origin : State}
    (ctx : Context base origin s) (valid : (squaredArea base).Valid) :
    Crypto.BlsFp2Mul.ARM64.readWords s.mem (squaredArea base).base 12 =
      Crypto.BlsFp2Mul.ARM64.readWords origin.mem (squaredArea base).base 12 := by
  unfold Crypto.BlsFp2Mul.ARM64.readWords
  apply List.map_congr_left
  intro j hj
  apply read64_eq_of_cells
  intro i
  apply ctx.literals _ ∘ Or.inl ∘ Or.inr ∘ Or.inl
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have small := List.mem_range.mp hj
  have bound := i.isLt
  exact caller_region_contains_offset _ valid _ (by change 8*j + i.val < 96; omega)

theorem affine_constants_stable {base : Address} {s origin : State}
    (ctx : Context base origin s) (constants : AffineConstants base origin) : AffineConstants base s := by
  have ex := read_field_agree (exponentArea base).base constants.exponentValid
    (fun p h => ctx.literals p (.inl (.inl (.inl (.inl h)))))
  have one := read_field_agree (oneArea base).base constants.oneValid
    (fun p h => ctx.literals p (.inl (.inl (.inl (.inr (.inl h))))))
  have modValid : (⟨(modulusArea base).base, 48⟩ : Region).Valid := by
    have h := constants.modulusValid
    change (modulusArea base).base.toNat + 56 ≤ 2^64 at h
    change (modulusArea base).base.toNat + 48 ≤ 2^64
    omega
  have mod := read_field_agree (modulusArea base).base modValid
    (fun p h => ctx.literals p (.inl (.inl (.inl (.inr (.inr ⟨h.1, by
      have upper := h.2
      change p.toNat < (modulusArea base).base.toNat + 48 at upper
      change p.toNat < (modulusArea base).base.toNat + 56
      omega⟩))))))
  have inv : s.mem.read64 ((modulusArea base).base + 48#64) =
      origin.mem.read64 ((modulusArea base).base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.literals _ ∘ Or.inl ∘ Or.inl ∘ Or.inl ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ constants.modulusValid _ (by
      change 48 + i.val < 56
      have := i.isLt
      omega)
  have words (r : Region) (extent : 48 ≤ r.bytes) (valid : r.Valid)
      (heldPool : ∀ p, r.Contains p → poolMember base p) :
      readWords s.mem r.base = readWords origin.mem r.base := by
    have small : (⟨r.base, 48⟩ : Region).Valid := by
      change r.base.toNat + r.bytes ≤ 2^64 at valid
      change r.base.toNat + 48 ≤ 2^64
      omega
    apply read_field_agree r.base small
    intro p h
    apply ctx.literals p (heldPool p ?_)
    exact ⟨h.1, Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left extent _)⟩
  let mulPool := Crypto.BlsG2Affine.ARM64.mulPool (Callee.affine.base base)
  have mulInverse : s.mem.read64 (mulPool.base + 48#64) =
      origin.mem.read64 (mulPool.base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.literals _ ∘ Or.inl ∘ Or.inr ∘ Or.inr ∘ Or.inl
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ constants.mulPoolValid _ (by
      change 48 + i.val < 56
      have := i.isLt
      omega)
  have signInverse : s.mem.read64 ((signConstantArea base).base + 48#64) =
      origin.mem.read64 ((signConstantArea base).base + 48#64) := by
    apply read64_eq_of_cells
    intro i
    apply ctx.literals _ ∘ Or.inr ∘ Or.inr ∘ Or.inr
    rw [BitVec.add_assoc, ← show BitVec.ofNat 64 48 = 48#64 from rfl, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ constants.signPoolValid _ (by
      change 48 + i.val < 56
      have := i.isLt
      omega)
  refine { constants with
    squaredValue := ?_
    exponentValue := (congrArg Crypto.BlsFpNeg.Words.value ex).trans constants.exponentValue
    oneValue := (congrArg Crypto.BlsFpNeg.Words.value one).trans constants.oneValue
    modulusValue := mod.trans constants.modulusValue
    inverseValue := inv.trans constants.inverseValue
    mulPoolValue := (words mulPool (by first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) constants.mulPoolValid fun _ h =>
      .inl (.inr (.inr (.inl h)))).trans constants.mulPoolValue
    mulPoolInverse := mulInverse.trans constants.mulPoolInverse
    signPoolValue := (words _ (by first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) constants.signPoolValid fun _ h =>
      .inr (.inr (.inr h))).trans constants.signPoolValue
    signPoolInverse := signInverse.trans constants.signPoolInverse
    inverseAddValue := (words _ (by first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) constants.inverseAddValid fun _ h =>
      .inl (.inl (.inr (.inl h)))).trans constants.inverseAddValue
    inverseNegateValue := (words _ (by first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) constants.inverseNegateValid fun _ h =>
      .inl (.inl (.inr (.inr h)))).trans constants.inverseNegateValue
    squarePoolValue := fun op => (words _ (by cases op <;> first | change 48 ≤ 48; decide | change 48 ≤ 56; decide) (constants.squarePoolValid op)
      fun _ h => .inl (.inr (.inr (.inr ⟨op, h⟩)))).trans (constants.squarePoolValue op) }
  rw [squared_stable ctx constants.squaredValid]
  exact constants.squaredValue

private theorem affine_pc_aligned {base : Address} (c : Invocation base) :
    (Callee.affine.base base).toNat % 4 = 0 := by
  unfold Callee.base
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
  decide

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
noncomputable def affineInvocation {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 128) (ctx : Context base c.cpu (entered .affine s)) :
    AffineInv (Callee.affine.base base) := by
  let t := entered .affine s
  have call := entered_effect .affine base s cur.pc
  have src : affInput t = input c.cpu := by
    change (⟨t.readReg64 .x0, 288⟩ : Region) = _
    rw [call.first]
    change (⟨s.readReg64 .x19, 288⟩ : Region) = _
    rw [cur.input]
    rfl
  have dst : affOutput t = affineArea c.cpu := by
    change (⟨t.readReg64 .x1, 192⟩ : Region) = _
    rw [call.second]
    change (⟨s.sp, 192⟩ : Region) = _
    rw [cur.stack, affine_area_eq]
  have frameEq : affFrame t = regionSlice (frame c.cpu) 0 1552 := by
    change (⟨t.sp - 1552#64, 1552⟩ : Region) = _
    rw [call.stack, cur.stack, BitVec.sub_sub]
    simp [regionSlice, frame, Crypto.HMACSHA256.stackRegion]
  have outInside (p : Address) (held : (affOutput t).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at held
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 1552+192 ≤ 1856; decide) p held
  have stackInside (p : Address) (held : (affFrame t).Contains p) : (frame c.cpu).Contains p := by
    rw [frameEq] at held
    exact regionSlice_inside _ _ _ (frame_valid c) (by change 0+1552 ≤ 1856; decide) p held
  have exclusive (p : Address) (held : (affScope (Callee.affine.base base) t).exclusive p) :
      (scope base c.cpu).exclusive p := by
    rcases held with r | r
    · exact .inr (outInside p r)
    · exact .inr (stackInside p r)
  have stack : t.sp = c.cpu.sp - 304#64 := call.stack.trans cur.stack
  have enough : 1552 ≤ t.sp.toNat := by
    rw [stack]
    have := frame_base_end c.cpu.sp 304 (by have := c.stackAvailable; omega)
    change (c.cpu.sp - 304#64).toNat + 304 = c.cpu.sp.toNat at this
    have := c.stackAvailable
    omega
  have spAligned : t.spAligned = true := by
    rw [State.spAligned, stack,
      Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub _ _ (eq_of_beq c.alignedSP) (by decide)]
    decide
  have alignedOutput : (affLayout t).outputBase.toNat % 8 = 0 := by
    change (t.readReg64 .x1).toNat % 8 = 0
    rw [call.second]
    change s.sp.toNat % 8 = 0
    rw [cur.stack]
    have h := Crypto.BlsFpToBytes.ARM64.StandardCall.stack_aligned_sub c.cpu.sp 304#64 (eq_of_beq c.alignedSP) (by decide)
    have nat := congrArg BitVec.toNat h
    change (c.cpu.sp - 304#64).toNat &&& (2^4-1) = 0 at nat
    rw [Nat.and_two_pow_sub_one_eq_mod] at nat
    omega
  have constants := affine_constants_stable ctx c.affineConstants
  refine {
    cpu := t
    pc := call.pc
    live := call.live.trans cur.live
    alignedPC := affine_pc_aligned c
    alignedSP := spAligned
    alignedReturn := ?_
    alignedInput := by rw [show (affLayout t).inputBase = (affInput t).base from rfl, src]; exact c.alignedInput
    alignedOutput := alignedOutput
    stackAvailable := enough
    validInput := src.symm ▸ c.validInput
    validOutput := dst.symm ▸ regionSlice_valid _ _ _ (frame_valid c) (by change 1552+192 ≤ 1856; decide)
    inputOutput := fun p h => c.stackInput p ⟨src ▸ h.1, outInside p h.2⟩
    inputStack := fun p h => c.stackInput p ⟨src ▸ h.1, stackInside p h.2⟩
    outputStack := ?_
    validCode := fun i => c.validCode (.affine i)
    loaded := fun i => ctx.loaded (.affine i)
    mulPoolValid := constants.mulPoolValid
    validSquare := constants.squaredValid
    inverseAddValid := constants.inverseAddValid
    inverseNegateValid := constants.inverseNegateValid
    squarePoolValid := constants.squarePoolValid
    inverseAddValue := constants.inverseAddValue
    inverseNegateValue := constants.inverseNegateValue
    squarePoolValue := constants.squarePoolValue
    mulPoolValue := constants.mulPoolValue
    mulPoolInverse := constants.mulPoolInverse
    exponentValid := constants.exponentValid
    exponentAligned := constants.exponentAligned
    oneValid := constants.oneValid
    modulusValid := constants.modulusValid
    noCodeWrite := fun p h ⟨i, held⟩ => c.noCodeWrite p (exclusive p h) ⟨.affine i, held⟩
    noConstantWrite := fun p h held => c.noConstantWrite p (exclusive p h) (.inl held)
    readInput := fun p held => ctx.read p (c.readInput p (src ▸ held))
    writeOutput := fun p held => ctx.write p (c.writeFrame p (outInside p held))
    readStack := fun p held => ctx.read p (c.readFrame p (stackInside p held))
    writeStack := fun p held => ctx.write p (c.writeFrame p (stackInside p held))
    readConstants := fun p held => ctx.read p (c.readConstants p (.inl held))
    canonical := ?_
    exponentValue := constants.exponentValue
    oneValue := constants.oneValue
    modulusValue := constants.modulusValue
    inverseValue := constants.inverseValue
    squareValue := constants.squaredValue }
  · rw [call.link]
    change (base + 140#64).toNat % 4 = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64), Nat.add_mod, c.alignedPC]
    decide
  · rw [dst, frameEq]
    intro p h
    exact Crypto.HMACSHA256.regionSlices_disjoint _ _ _ _ _ (frame_valid c)
      (by decide : 0 + 1552 ≤ 1552) (by change 1552+192 ≤ 1856; decide) p h.symm
  · rw [point_stable ctx c.validInput (call.first.trans cur.input)]
    exact c.canonical

theorem Context.enter {base : Address} {origin s : State} (child : Callee)
    (off : s.pc = base + BitVec.ofNat 64 (child.offset - 8)) (ctx : Context base origin s) :
    Context base origin (entered child s) := by
  have mem := (entered_effect child base s off).memory
  exact ⟨by rw [mem]; exact ctx.loaded, by rw [mem]; exact ctx.read, by rw [mem]; exact ctx.write,
    by rw [mem]; exact ctx.inputs, by rw [mem]; exact ctx.literals⟩

private theorem affine_cpu {base : Address} (c : Invocation base) {s : State}
    (cur : Cursor base c.cpu s 128) (ctx : Context base c.cpu (entered .affine s)) :
    (affineInvocation c cur ctx).cpu = entered .affine s := rfl

structure SamePublic (a b : State) : Prop where
  stack : a.sp = b.sp
  input : (input a).base = (input b).base
  output : (output a).base = (output b).base
  returnAddress : a.readReg64 .lr = b.readReg64 .lr

structure AfterAffine (base : Address) (origin before out : State) : Prop where
  cursor : Cursor base origin out 140
  platform : Platform before out
  infinity : out.readReg64 .x21 = before.readReg64 .x21
  pointValue : ((Crypto.BlsFp6Neg.readFp2 out.mem (affineArea origin).base).values,
    (Crypto.BlsFp6Neg.readFp2 out.mem (affineY origin).base).values) =
    Crypto.BlsG2Affine.reference (point origin)
  unchanged : ∀ p, ¬(regionSlice (frame origin) 0 1744).Contains p → out.mem.cells p = before.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6500000 in
private theorem affine_result {base : Address} (c : Invocation base) {s t : State}
    (atSite : Cursor base c.cpu s 128) (ctx : Context base c.cpu (entered .affine s))
    (result : Crypto.BlsG2Affine.ARM64.SerialResult (affineInvocation c atSite ctx) t) :
    AfterAffine base c.cpu s t := by
  let entry := affineInvocation c atSite ctx
  let call := entered_effect .affine base s atSite.pc
  have same : entry.cpu = entered .affine s := affine_cpu _ _ _
  have x0 : entry.cpu.readReg64 .x0 = c.cpu.readReg64 .x0 := by
    rw [same]; exact call.first.trans atSite.input
  have x1 : entry.cpu.readReg64 .x1 = s.sp := by rw [same]; exact call.second
  have dst : affOutput entry.cpu = affineArea c.cpu := by
    change (⟨entry.cpu.readReg64 .x1, 192⟩ : Region) = _
    rw [x1, atSite.stack, affine_area_eq]
  have stack : entry.cpu.sp = c.cpu.sp - 304#64 := by rw [same, call.stack, atSite.stack]
  have frameEq : affFrame entry.cpu = regionSlice (frame c.cpu) 0 1552 := by
    change (⟨entry.cpu.sp - 1552#64, 1552⟩ : Region) = _
    rw [stack, BitVec.sub_sub]
    simp [regionSlice, frame, Crypto.HMACSHA256.stackRegion]
  have keep (i : Fin 13) := congrFun result.abi.nonvolatile i
  have bounds (p : Address) (off len : Nat) (size : off + len ≤ 1744)
      (held : (regionSlice (frame c.cpu) off len).Contains p) :
      (regionSlice (frame c.cpu) 0 1744).Contains p :=
    Crypto.HMACSHA256.regionSlice_subset _ off len 0 1744 (frame_valid c)
      (Nat.zero_le _) size (by change 1744 ≤ 1856; decide) p held
  have value := result.value
  change Crypto.BlsG2Affine.ARM64.outputValue entry.cpu t = _ at value
  have inPoint : Crypto.BlsG2Affine.ARM64.inputPoint entry.cpu = point c.cpu := by
    rw [same]
    exact point_stable ctx c.validInput (call.first.trans atSite.input)
  rw [inPoint] at value
  have coord0 : (affineArea c.cpu).base = entry.cpu.readReg64 .x1 := by
    rw [affine_area_eq, x1, atSite.stack]
  have coord1 : (affineY c.cpu).base = entry.cpu.readReg64 .x1 + 96#64 := by
    rw [affine_y_eq, x1, atSite.stack]
  have kept : Platform (entered .affine s) t := by
    have h := platform_of_abi result.abi
    rw [same] at h
    exact h
  refine ⟨⟨?_, result.abi.stack.trans stack, result.live, ?_, ?_⟩, (invoke_platform .affine s).trans kept, ?_, ?_, ?_⟩
  · rw [result.returns, same, call.link]
    rfl
  · have preserve : t.readReg64 .x19 = entry.cpu.readReg64 .x19 := keep 1
    exact preserve.trans (by rw [same, call.input, atSite.input])
  · have preserve : t.readReg64 .x20 = entry.cpu.readReg64 .x20 := keep 2
    exact preserve.trans (by rw [same, call.output, atSite.output])
  · have preserve : t.readReg64 .x21 = entry.cpu.readReg64 .x21 := keep 3
    exact preserve.trans (by rw [same, call.infinity])
  · rw [coord0, coord1]
    change ((Crypto.BlsFp6Neg.readFp2 t.mem (entry.cpu.readReg64 .x1 + 0#64)).values,
      (Crypto.BlsFp6Neg.readFp2 t.mem (entry.cpu.readReg64 .x1 + 96#64)).values) = _ at value
    simpa only [BitVec.add_zero] using value
  · intro p off
    have awayOut : ¬(affOutput entry.cpu).Contains p := by
      rw [dst]
      exact fun held => off (bounds p 1552 192 (by decide) held)
    have awayStack : ¬(affFrame entry.cpu).Contains p := by
      rw [frameEq]
      exact fun held => off (bounds p 0 1552 (by decide) held)
    exact (result.outside p awayOut awayStack).trans (congrArg (fun m : Arm64.Memory => m.cells p) (by
      change entry.cpu.mem = s.mem
      rw [same, call.memory]))

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
theorem affine_pair {base : Address} (a b : Invocation base) {s t : State}
    (curA : Cursor base a.cpu s 128) (curB : Cursor base b.cpu t 128)
    (ctxA : Context base a.cpu s) (ctxB : Context base b.cpu t) (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length ≤ Crypto.BlsG2Affine.ARM64.instructionBound ∧
      LinkedExecution (imageAt base) s (invokeEvents .affine s ++ events) outA ∧
      LinkedExecution (imageAt base) t (invokeEvents .affine t ++ events) outB ∧
      AfterAffine base a.cpu s outA ∧ AfterAffine base b.cpu t outB := by
  let infoA := ctxA.enter .affine curA.pc
  let infoB := ctxB.enter .affine curB.pc
  let left := affineInvocation a curA infoA
  let right := affineInvocation b curB infoB
  have calledA := entered_effect .affine base s curA.pc
  have calledB := entered_effect .affine base t curB.pc
  have sp : s.sp = t.sp := by rw [curA.stack, curB.stack, same.stack]
  have input : s.readReg64 .x19 = t.readReg64 .x19 := by rw [curA.input, curB.input, same.input]
  have shared : Crypto.BlsG2Affine.ARM64.SamePublic left.cpu right.cpu := by
    change Crypto.BlsG2Affine.ARM64.SamePublic (entered .affine s) (entered .affine t)
    exact ⟨calledA.stack.trans (sp.trans calledB.stack.symm),
      calledA.first.trans (input.trans calledB.first.symm),
      calledA.second.trans (sp.trans calledB.second.symm), calledA.link.trans calledB.link.symm⟩
  obtain ⟨outA, outB, events, limit, runA, runB, resultA, resultB⟩ :=
    Crypto.BlsG2Affine.ARM64.paired left right shared
  have edgeA := invoke_segment .affine curA.pc (ctxA.loaded .wrapper) curA.live
  have edgeB := invoke_segment .affine curB.pc (ctxB.loaded .wrapper) curB.live
  exact ⟨outA, outB, events, limit, edgeA.append (embed_affine runA), edgeB.append (embed_affine runB),
    affine_result a curA infoA resultA, affine_result b curB infoB resultB⟩

end Crypto.BlsG2Compress.ARM64
