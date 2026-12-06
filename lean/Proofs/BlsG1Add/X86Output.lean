import Proofs.BlsG1Add.X86SelectorDone
import Proofs.BlsG1Double.Output

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 5900000

namespace Crypto.BlsG1Add.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read byteView_read64)
open Crypto.BlsG1Double (pointRegion pointValue coordinates readPoint decode point_value decode_coordinates)
open Crypto.BlsFp6Mul (fromFp)
open Crypto.BlsFp2Mul (fieldValue read_field_agree)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsG1Add.ARM64 (storeWords infinityWord)
open EthLib.Cryptography.Bls (G1 Fp)

private theorem observed_some {α : Type} {work : Fin 15 → Option α} {a b c d x y z : α}
    (known : observed work = some (a,b,c,d,x,y,z)) :
    work 2 = some a ∧ work 3 = some b ∧ work 4 = some c ∧ work 5 = some d ∧
      work 12 = some x ∧ work 13 = some y ∧ work 14 = some z := by
  unfold observed at known
  cases h₂ : work 2 with
  | none => simp [h₂] at known
  | some v₂ =>
    cases h₃ : work 3 with
    | none => simp [h₂,h₃] at known
    | some v₃ =>
      cases h₄ : work 4 with
      | none => simp [h₂,h₃,h₄] at known
      | some v₄ =>
        cases h₅ : work 5 with
        | none => simp [h₂,h₃,h₄,h₅] at known
        | some v₅ =>
          cases h₁₂ : work 12 with
          | none => simp [h₂,h₃,h₄,h₅,h₁₂] at known
          | some v₁₂ =>
            cases h₁₃ : work 13 with
            | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃] at known
            | some v₁₃ =>
              cases h₁₄ : work 14 with
              | none => simp [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] at known
              | some v₁₄ =>
                simpa [h₂,h₃,h₄,h₅,h₁₂,h₁₃,h₁₄] using known

private def rawCoordinates (p : BlsG1Neg.Point) :=
  (EthLib.Base.ByteOrder.ofLE p.x, EthLib.Base.ByteOrder.ofLE p.y, EthLib.Base.ByteOrder.ofLE p.z)

theorem infinity_value (initial final : Cpu) (pool work : Val)
    (valid : (pointRegion work).Valid)
    (known : byteView final.mem = storeWords work (byteView initial.mem)
      (xyWrites (fun i => (byteView initial.mem).read64 (pool+BitVec.ofNat 64 (8*i))) 6 ++ zWrites 6)) :
    pointValue (byteView final.mem) work =
      ((readWords (byteView initial.mem) pool).value,(readWords (byteView initial.mem) pool).value,0) := by
  let out := byteView final.mem
  have word (i : Fin 3) (j : Fin 6) :
      out.read64 (work+BitVec.ofNat 64 (48 * Fin.val i)+BitVec.ofNat 64 (8 * Fin.val j)) =
        if i.val < 2 then (byteView initial.mem).read64 (pool+BitVec.ofNat 64 (8*j.val)) else 0#64 := by
    let index : Fin 18 := ⟨6 * Fin.val i+j.val,by have := i.isLt; have := j.isLt; omega⟩
    have hit := materialized_word work (byteView initial.mem) valid
      (fun i => (byteView initial.mem).read64 (pool+BitVec.ofNat 64 (8*i))) index
    change _ = if i.val < 2 then (byteView initial.mem).read64 (pool+BitVec.ofNat 64 (8*j.val)) else 0#64
    dsimp only [out]
    rw [known,BitVec.add_assoc,← BitVec.ofNat_add,
      show 48 * Fin.val i+8 * Fin.val j = 8 * (6 * Fin.val i+j.val) by omega,hit]
    unfold infinityWord
    have mod : (6 * Fin.val i+j.val)%6 = j.val := by omega
    have early : 6 * Fin.val i+j.val < 12 ↔ i.val < 2 := by have := j.isLt; omega
    simp only [index,mod,early]
  have lane0 : readWords out (work) = readWords (byteView initial.mem) pool := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 0 0),
      (by simpa [] using word 0 1),
      (by simpa [] using word 0 2),
      (by simpa [] using word 0 3),
      (by simpa [] using word 0 4),
      (by simpa [] using word 0 5)⟩
  have lane1 : readWords out (work+48#64) = readWords (byteView initial.mem) pool := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 1 0),
      (by simpa [] using word 1 1),
      (by simpa [] using word 1 2),
      (by simpa [] using word 1 3),
      (by simpa [] using word 1 4),
      (by simpa [] using word 1 5)⟩
  have lane2 : readWords out (work+96#64) = ⟨0#64,0#64,0#64,0#64,0#64,0#64⟩ := by
    simp only [readWords,Words.mk.injEq]
    exact ⟨(by simpa [] using word 2 0),
      (by simpa [] using word 2 1),
      (by simpa [] using word 2 2),
      (by simpa [] using word 2 3),
      (by simpa [] using word 2 4),
      (by simpa [] using word 2 5)⟩
  unfold pointValue BlsFp2Mul.fieldValue
  change ((readWords out (work)).value,(readWords out (work+48#64)).value,
    (readWords out (work+96#64)).value) = _
  rw [lane0,lane1,lane2]
  rfl

theorem selector_value {base : Val} (c : Invocation base) {s t : Cpu} (front : Front c s)
    (ready : Ready c s (readyLoop s)) (out : SelectorResult c s t) :
    pointValue (byteView t.mem) ((layout c.cpu).work+576#64) = reference (firstPoint c.cpu) (secondPoint c.cpu) := by
  let u := readyLoop s
  let start := selectorEntered s
  let l := layout c.cpu
  let p := decode (firstPoint c.cpu)
  let q := decode (secondPoint c.cpu)
  have pv := source_canonical l (byteView c.cpu.mem) false (c.canonicalInput false)
  have qv := source_canonical l (byteView c.cpu.mem) true (c.canonicalInput true)
  obtain ⟨values, measured, measuredBy⟩ := front.work
  have observed := observed_some measured
  have entryWork (addr : Val) (hit : (workRegion l).Contains addr) : ¬(selectorSaved s).Contains addr :=
    fun saved => (layout_valid c).spillWork addr ⟨selector_saved_inside c front.ready addr saved,hit⟩
  have entryInput (side : Bool) (addr : Val) (hit : (pointRegion (source l side)).Contains addr) :
      ¬(selectorSaved s).Contains addr :=
    fun saved => c.stackSource side addr ⟨spill_inside c addr (selector_saved_inside c front.ready addr saved),hit⟩
  have cell_eq (a b : Mem) (addr : Val) (same : a.read addr = b.read addr) :
      (byteView a).cells addr = (byteView b).cells addr := by
    simp only [byteView,Arm64.Memory.ofFn,same]
  have orig (side : Bool) :
      pointValue (byteView s.mem) (source l side) = if side then coordinates q else coordinates p := by
    cases side
    · exact (point_value _ _).trans ((congrArg rawCoordinates front.first).trans (decode_coordinates _ pv).symm)
    · exact (point_value _ _).trans ((congrArg rawCoordinates front.second).trans (decode_coordinates _ qv).symm)
  have input (a : Cpu) (side : Bool)
      (frame : ∀ addr, (pointRegion (source l side)).Contains addr → a.mem.read addr = s.mem.read addr) :
      pointValue (byteView a.mem) (source l side) = if side then coordinates q else coordinates p := by
    apply Eq.trans (point_agrees _ _ _ (c.sourceValid side) (fun addr h => cell_eq _ _ _ (frame addr h)))
    exact orig side
  have selectedInput (side : Bool) :
      pointValue (byteView u.mem) (source l side) = if side then coordinates q else coordinates p := by
    apply input
    intro addr hit
    exact ready.frame addr (fun work => c.stackSource side addr ⟨infinity_inside c addr work,hit⟩)
      (entryInput side addr hit)
  have same (off : Nat) (later : 144 ≤ off) (fits : off+144 ≤ 720) :
      pointValue (byteView u.mem) (l.work+BitVec.ofNat 64 off) =
        pointValue (byteView s.mem) (l.work+BitVec.ofNat 64 off) := by
    have valid := (layout_valid c).work
    apply point_agrees _ _ _ (slice_valid _ off 144 valid fits (by decide))
    intro addr hit
    apply cell_eq
    exact ready.frame addr (fun h => slices_disjoint _ 0 144 off 144 valid later fits (by decide) (by decide)
      addr ⟨infinity_slice l ▸ h,hit⟩) (entryWork addr (slice_inside _ off 144 valid fits (by decide) addr hit))
  have first : pointValue (byteView u.mem) (Candidate.first.address u) = coordinates p := by
    change pointValue (byteView u.mem) (u.regs.get .rbx) = _
    rw [ready.ptr.first]
    exact selectedInput false
  have second : pointValue (byteView u.mem) (Candidate.second.address u) = coordinates q := by
    change pointValue (byteView u.mem) (u.regs.get .rbp) = _
    rw [ready.ptr.second]
    exact selectedInput true
  have generic : pointValue (byteView u.mem) (Candidate.general.address u) = coordinates (polynomial p q) := by
    change pointValue (byteView u.mem) (u.regs.get .r13+576#64) = _
    rw [ready.ptr.work]
    apply (same 576 (by decide) (by decide)).trans
    change pointValue (byteView s.mem) (l.work+576#64) = _
    unfold pointValue
    have y : l.work+576#64+48#64 = l.work+624#64 := by rw [BitVec.add_assoc]; rfl
    have z : l.work+576#64+96#64 = l.work+672#64 := by rw [BitVec.add_assoc]; rfl
    rw [y,z]
    exact Prod.ext (measuredBy 12 _ observed.2.2.2.2.1 (by decide))
      (Prod.ext (measuredBy 13 _ observed.2.2.2.2.2.1 (by decide)) (measuredBy 14 _ observed.2.2.2.2.2.2 (by decide)))
  have dbl : pointValue (byteView u.mem) (Candidate.doubled.address u) = coordinates p.double := by
    change pointValue (byteView u.mem) (u.regs.get .r13+288#64) = _
    rw [ready.ptr.work]
    exact (same 288 (by decide) (by decide)).trans front.doubled
  have zero : pointValue (byteView u.mem) (Candidate.infinity.address u) = coordinates (G1.zero : G1 Fp) := by
    change pointValue (byteView u.mem) (u.regs.get .r13) = _
    rw [ready.ptr.work]
    have truth := infinity_value (probes start) u (oneRegion base).base l.work (infinity_valid c) ready.state.memory
    have poolValid : (oneRegion base).Valid := slice_valid _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide)
    have one : (readWords (byteView start.mem) (oneRegion base).base).value = 2^384 % modulus := by
      apply Eq.trans _ front.one
      apply congrArg Words.value
      apply read_field_agree _ poolValid
      intro addr hit
      apply cell_eq
      exact selector_entry_outside c front.ready addr (fun saved =>
        c.stackPool addr ⟨spill_inside c addr (selector_saved_inside c front.ready addr saved),
          slice_inside _ 56 48 c.poolValid (by change 104 ≤ 104; decide) (by decide) addr hit⟩)
    rw [truth,ready.probes.memory,one]
    rfl
  have fi : Probe.firstZero.answer start = (fromFp p.z == 0) := by
    have xy := input start false (fun addr hit => selector_entry_outside c front.ready addr (entryInput false addr hit))
    change (fieldValue (byteView start.mem) (start.regs.get .rbx+96#64) == 0) = _
    rw [ready.start.first]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) xy)
  have si : Probe.secondZero.answer start = (fromFp q.z == 0) := by
    have xy := input start true (fun addr hit => selector_entry_outside c front.ready addr (entryInput true addr hit))
    change (fieldValue (byteView start.mem) (start.regs.get .rbp+96#64) == 0) = _
    rw [ready.start.second]
    exact congrArg (· == 0) (congrArg (fun x : Nat × Nat × Nat => x.2.2) xy)
  have savedWork (i : Fin 15) : temporaryValue l (byteView start.mem) i = temporaryValue l (byteView s.mem) i := by
    apply congrArg Words.value
    apply read_field_agree _ (workSlot_valid (layout_valid c) i)
    intro addr hit
    apply cell_eq
    exact selector_entry_outside c front.ready addr (entryWork addr (workSlot_inside (layout_valid c) i addr hit))
  have su : Probe.sameU.answer start = (fromFp (project p q).u1 == fromFp (project p q).u2) := by
    change (fieldValue (byteView start.mem) (start.regs.get .r13+96#64) ==
        fieldValue (byteView start.mem) (start.regs.get .r13+144#64)) = _
    rw [ready.start.work]
    exact congrArg₂ (fun x y : Nat => x == y) ((savedWork 2).trans (measuredBy 2 _ observed.1 (by decide)))
      ((savedWork 3).trans (measuredBy 3 _ observed.2.1 (by decide)))
  have sv : Probe.sameS.answer start = (fromFp (project p q).s1 == fromFp (project p q).s2) := by
    change (fieldValue (byteView start.mem) (start.regs.get .r13+192#64) ==
        fieldValue (byteView start.mem) (start.regs.get .r13+240#64)) = _
    rw [ready.start.work]
    exact congrArg₂ (fun x y : Nat => x == y) ((savedWork 4).trans (measuredBy 4 _ observed.2.2.1 (by decide)))
      ((savedWork 5).trans (measuredBy 5 _ observed.2.2.2.1 (by decide)))
  rw [out.memory, reference, select_matches_reference]
  change pointValue (selectionMemory u _ 18) (l.work+576#64) = _
  rw [← ready.ptr.output]
  have result (k : Candidate) :
      pointValue (selectionMemory u k 18) (u.regs.get .r12) = pointValue (byteView u.mem) (k.address u) :=
    BlsG1Double.chosen_point (byteView u.mem) (u.regs.get .r12) (k.address u) 0#64 true
  rw [result]
  unfold choice
  rw [map_select (fun k : Candidate => pointValue (byteView u.mem) (k.address u))]
  rw [first,second,generic,dbl,zero,fi,si,su,sv]

end Crypto.BlsG1Add.X86_64
