import Proofs.BlsFp12MulStandard.ARMContext
import Proofs.BlsFp6MulStandard.ARMPaired

namespace Crypto.BlsFp12MulStandard.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.BlsFp6Neg (readFp6)
open Crypto.BlsFp12Mul (decode_canonical)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFp6Inverse.ARM64 (childBase)

set_option maxRecDepth 18000
set_option maxHeartbeats 4000000

theorem apart_fields {l : Layout} (v : l.Valid) {dst : Destination} {op : Operand}
    (apart : op.apart dst = true) :
    (l.field op.group op.index).Disjoint (l.field dst.group dst.index) := by
  apply fields_disjoint v (by simp [Destination.writable])
  cases op <;> cases dst <;>
    simp_all [Operand.apart, Operand.group, Operand.index, Destination.group, Destination.index]
  all_goals exact Ne.symm (by assumption)

namespace Product

private abbrev site (d : Destination) (a b : Operand) : Site := ⟨d, .multiply a b⟩

private def src (a b : Operand) (hi : Bool) : Operand := if hi then b else a

private theorem source_address {base : Address} {origin s : State} {offset d a b}
    (entry : Entered base origin s (site d a b) offset) (hi : Bool) :
    (BlsFp6MulStandard.ARM64.layout s).inputBase hi =
      (layout origin).address (src a b hi).group (src a b hi).index := by
  cases hi
  · exact entry.argument0 (.source a) rfl
  · exact entry.argument1 (.source b) rfl

private theorem dest_address {base : Address} {origin s : State} {offset d a b}
    (entry : Entered base origin s (site d a b) offset) :
    s.readReg64 .x2 = (layout origin).address d.group d.index :=
  entry.argument2 (.target d) rfl

private theorem frame_eq {base : Address} {origin s : State} {offset d a b}
    (entry : Entered base origin s (site d a b) offset) :
    BlsFp6MulStandard.ARM64.frame s = (layout origin).child := by
  rw [nested_frame]
  change (⟨s.sp - 1744#64, 1744⟩ : Region) = _
  rw [entry.pointers.work]
  rfl

private noncomputable def invoke {base : Address} (c : Invocation base) {s : State} {offset d a b}
    (entry : Entered base c.cpu s (site d a b) offset) (ctx : Context base c.cpu s)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical) :
    BlsFp6MulStandard.ARM64.Invocation (multiplyBase base) := by
  let l := layout c.cpu
  have reads (hi : Bool) : BlsFp6MulStandard.ARM64.inputArea s hi =
      l.field (src a b hi).group (src a b hi).index := by
    change (⟨(BlsFp6MulStandard.ARM64.layout s).inputBase hi, 288⟩ : Region) = _
    rw [source_address entry]
    rfl
  have writes : BlsFp6MulStandard.ARM64.outputArea s = l.field d.group d.index := by
    change (⟨s.readReg64 .x2, 288⟩ : Region) = _
    rw [dest_address entry]
    rfl
  have nested := frame_eq entry
  have valid := valid_layout c
  have fit : 1744 ≤ s.sp.toNat := by
    rw [entry.pointers.work]
    have total := c.stackAvailable
    have endpoint := frame_base_end c.cpu.sp 1248 (by unfold stackBytes at total; omega)
    change 1744 ≤ (c.cpu.sp - 1248#64).toNat
    unfold stackBytes at total
    omega
  have narrow (p : Address) (h : (BlsFp6MulStandard.ARM64.scope (multiplyBase base) s).exclusive p) :
      (scope base c.cpu).exclusive p :=
    h.elim (fun out => writable c d p (writes ▸ out))
      (fun stack => .inr (child_inside c p (nested ▸ stack)))
  have square := BlsFp2Mul.ARM64.readWords_of_cells _ _ c.validSquare
    (fun p held => ctx.constants p (.inl (.inl held)))
  have aligned := aligned_child c arm64MulDelta (by decide +kernel)
  refine {
    cpu := s
    pc := entry.pc
    live := entry.live
    alignedBase := aligned
    alignedPC := by change (childBase base arm64MulDelta).toNat % 4 = 0; omega
    alignedSP := work_aligned c entry.pointers
    alignedReturn := entry.linkAligned
    alignedInput := fun hi => by rw [source_address entry]; exact address_aligned c (.source (src a b hi))
    alignedOutput := by
      change (s.readReg64 .x2).toNat % 8 = 0
      rw [dest_address entry]
      exact address_aligned c (.target d)
    stackAvailable := fit
    validInput := fun hi => (reads hi).symm ▸ field_valid valid _ _
    validOutput := writes.symm ▸ field_valid valid d.group d.index
    inputOutput := ?_
    inputStack := ?_
    outputStack := ?_
    validCode := fun i => c.validCode (.multiply i)
    loaded := fun i => ctx.loaded (.multiply i)
    poolValid := c.validPool .product
    scalarPoolValid := fun op => c.validPool (.multiply op)
    scalarPoolAligned := fun op => c.alignedPool (.multiply op)
    scalarModuli := fun op => ctx.modulus c (.multiply op)
    poolModulus := ctx.modulus c .product
    poolInverse := (ctx.word c .product rfl).trans c.constantValues.inverseValue
    validSquare := c.validSquare
    noCodeWrite := fun p h ⟨i, hit⟩ => c.noCodeWrite p (narrow p h) ⟨.multiply i, hit⟩
    noConstantWrite := fun p h hit => c.noConstantWrite p (narrow p h) (.inl hit)
    readInput := fun hi p h => read_operand c ctx (src a b hi) p (reads hi ▸ h)
    writeOutput := fun p h => write_destination c ctx d p (writes ▸ h)
    readOutput := fun p h => ctx.read p ((writable c d p (writes ▸ h)).elim (c.readOutput p) (c.readStack p))
    readStack := fun p h => ctx.read p (c.readStack p (child_inside c p (nested ▸ h)))
    writeStack := fun p h => ctx.write p (c.writeStack p (child_inside c p (nested ▸ h)))
    readConstants := fun p h => ctx.read p (c.readConstants p (.inl h))
    canonical := ?_
    squareValue := (congrArg Crypto.Kzg.FrMul.pack square).trans c.constantValues.squareValue }
  · intro hi
    rw [reads, writes]
    have split : a.apart d = true ∧ b.apart d = true := Bool.and_eq_true _ _ |>.mp apart
    cases hi
    · exact apart_fields valid split.1
    · exact apart_fields valid split.2
  · intro hi
    rw [reads, nested]
    exact fun p h => valid.childApart _ p ⟨h.2, field_inside valid _ _ p h.1⟩
  · rw [writes, nested]
    exact fun p h => valid.childApart _ p ⟨h.2, field_inside valid _ _ p h.1⟩
  · intro hi
    rw [source_address entry]
    cases hi
    · exact (decode_canonical _).mpr ca
    · exact (decode_canonical _).mpr cb

private theorem result {base : Address} (c : Invocation base) {s out : State} {offset d a b events}
    (entry : Entered base c.cpu s (site d a b) offset) (ctx : Context base c.cpu s)
    (apart : (site d a b).disjoint = true)
    (ca : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (cb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (path : Crypto.ARM64.Linked.LinkedExecution (BlsFp6MulStandard.ARM64.imageAt (multiplyBase base))
      s events out)
    (returned : BlsFp6MulStandard.ARM64.SerialResult (invoke c entry ctx apart ca cb) out) :
    ChildResult base c.cpu s out (site d a b) events := by
  have cpu : (invoke c entry ctx apart ca cb).cpu = s := rfl
  refine ⟨embed_multiply path, ⟨?_, ?_⟩, returned.returns, returned.live, returned.abi.stack,
    BlsFp6Mul.ARM64.ModeledCPUABI.register_frame returned.abi⟩
  · have value := returned.value
    rw [cpu] at value
    change (readFp6 out.mem (s.readReg64 .x2)).values =
      BlsFp6Mul.ethlibReference (readFp6 s.mem (s.readReg64 .x0)).bytes
        (readFp6 s.mem (s.readReg64 .x1)).bytes at value
    rw [entry.argument0 (.source a) rfl, entry.argument1 (.source b) rfl, dest_address entry] at value
    exact value
  · intro p stack slot
    have outside := returned.outside p
    rw [cpu, frame_eq entry] at outside
    apply outside ?_ stack
    change ¬(⟨s.readReg64 .x2, 288⟩ : Region).Contains p
    rw [dest_address entry]
    exact slot

theorem pair {base : Address} (c d : Invocation base) (dst : Destination) (a b : Operand)
    {s t : State} {offset} (apart : (site dst a b).disjoint = true)
    (left : Entered base c.cpu s (site dst a b) offset) (right : Entered base d.cpu t (site dst a b) offset)
    (ctxL : Context base c.cpu s) (ctxR : Context base d.cpu t)
    (la : (coefficients (layout c.cpu) s.mem a.group a.index).canonical)
    (lb : (coefficients (layout c.cpu) s.mem b.group b.index).canonical)
    (ra : (coefficients (layout d.cpu) t.mem a.group a.index).canonical)
    (rb : (coefficients (layout d.cpu) t.mem b.group b.index).canonical)
    (sameLayout : layout c.cpu = layout d.cpu) (sameSP : s.sp = t.sp) :
    ∃ outL outR events, events.length ≤ BlsFp6MulStandard.ARM64.instructionBound ∧
      ChildResult base c.cpu s outL (site dst a b) events ∧
      ChildResult base d.cpu t outR (site dst a b) events := by
  have same : BlsFp6MulStandard.ARM64.SamePublic s t := by
    refine ⟨sameSP, ?_, ?_, ?_, left.link.trans right.link.symm⟩
    · rw [left.argument0 (.source a) rfl, right.argument0 (.source a) rfl, sameLayout]
    · rw [left.argument1 (.source b) rfl, right.argument1 (.source b) rfl, sameLayout]
    · rw [dest_address left, dest_address right, sameLayout]
  obtain ⟨outL, outR, events, bound, walkL, walkR, resultL, resultR⟩ :=
    BlsFp6MulStandard.ARM64.paired (invoke c left ctxL apart la lb)
      (invoke d right ctxR apart ra rb) same
  exact ⟨outL, outR, events, bound, result c left ctxL apart la lb walkL resultL,
    result d right ctxR apart ra rb walkR resultR⟩

end Product
end Crypto.BlsFp12MulStandard.ARM64
