import Proofs.Ed25519PointDecode.X86AdmitPower

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ObservedByte savedReg)
open Crypto.X25519.Add (fieldRegion)
open Crypto.Ed25519.FePow.X86_64 (fieldAt exponentValue)
open Crypto.Ed25519.PointAdd.X86_64 (memoryWordsAgrees)
open Crypto.Ed25519.PointEncode.ARM64 (slice_inside)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken)

theorem NativePath.widen {base : Val} {a b : Authority} {s t : Cpu} {events : List Event}
    (p : NativePath base a s events t) (sub : Subset a b) : NativePath base b s events t := by
  induction p with
  | nil => exact .nil _
  | step live fetched form rights _ ih => exact .step live fetched form (permits_weaken sub rights) ih

def FieldOperation.value : FieldOperation → PointEncode.Encoding → PointEncode.Encoding → PointEncode.Encoding
  | .mul => PointDecode.mul
  | .add => PointDecode.add
  | .sub => PointDecode.sub
  | .pow => Crypto.Ed25519.FePow.foldedReference
  | .freeze => fun x _ => PointDecode.freeze x

def slotValue {base : Val} (c : Caller base) (s : Cpu) (a : Slot) : PointEncode.Encoding :=
  fieldAt s (a.area c).base

theorem Admission.keepsSlot {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {dispatchEvents : List Event} (a : Admission c s i k dispatchEvents)
    (x : Slot) (valid : x.Valid) : slotValue c (entered i s) x = slotValue c s x := by
  unfold slotValue fieldAt
  apply congrArg Crypto.X25519.Add.Words.bytes
  apply memoryWordsAgrees _ _ _ ((x.field c).symm ▸ x.extent c valid)
  intro p hit
  exact a.dispatch.keeps p (fun link => Slot.workApart c valid (by decide : 232 + 8 ≤ 240) (by decide) p
    ⟨a.placement.dispatchLink ▸ link, x.field c ▸ hit⟩)

theorem stageArgumentSaved (i : Fin fieldStages.size) (j : Fin 6) :
    (stageAt i).argument (savedReg j) = .register (savedReg j) := by
  fin_cases i <;> fin_cases j <;> rfl

theorem Caller.childEffect {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {dispatchEvents : List Event} (a : Admission c s i k dispatchEvents)
    {out : Cpu} {childEvents : List Event} {value : PointEncode.Encoding} {scratch : Val → Prop}
    (result : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
      ((destinationSlot i).area c).base value scratch)
    (write : ∀ p, scratch p → (workSlice c 0 240).Contains p) :
    NativePath base c.clipped s (dispatchEvents ++ childEvents) out ∧
      (dispatchEvents ++ childEvents).length ≤ childInstructionBound + 8 ∧ Placement base c out ∧ out.rip = (stageAt i).resume base ∧
      out.regs.get .rax = 0 ∧ slotValue c out (destinationSlot i) = value ∧
      (∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)) ∧
      (∀ p, ¬((destinationSlot i).area c).Contains p → ¬(workSlice c 0 240).Contains p →
        out.mem.read p = s.mem.read p) := by
  have path := a.dispatch.path.append result.path
  have registers (j : Fin 6) : out.regs.get (savedReg j) = s.regs.get (savedReg j) := by
    rw [result.registers]
    have notSP : savedReg j ≠ .rsp := by fin_cases j <;> decide
    rw [entered, a.dispatch.registers _ notSP, stageArgumentSaved]
    rfl
  have stack : out.regs.get .rsp = frameBase c.cpu := by
    rw [result.stack, entered, a.dispatch.stack, BitVec.sub_add_cancel, a.placement.stack]
  have output : out.regs.get .rbx = c.cpu.regs.get .rsi :=
    (registers ⟨0, by decide⟩).trans a.placement.output
  refine ⟨path, ?_, ⟨stack, output, result.live, fun r => path.keepsImage r (a.placement.images r)⟩,
    result.returned.trans a.dispatch.link, result.status, result.bytes, registers, ?_⟩
  · simpa only [List.length_append, Nat.add_comm] using Nat.add_le_add a.dispatch.bound result.bound
  · intro p offDst offWork
    refine (result.keeps p (fun hit => offDst ((destinationSlot i).field c ▸ hit))
      (fun hit => offWork (write p hit))).trans (a.dispatch.keeps p ?_)
    intro hit
    have shape : workSlice c 232 8 = Crypto.Ed25519.PointEncode.ARM64.slice (workSlice c 0 240) 232 8 := by
      simp [workSlice, Crypto.Ed25519.PointEncode.ARM64.slice]
    have work : (workSlice c 0 240).Valid :=
      Crypto.Ed25519.PointEncode.ARM64.slice_valid c.storageValid (by decide : 0 + 240 ≤ 648) (by decide)
    exact offWork (slice_inside work (by decide : 232 + 8 ≤ 240) (by decide) p (shape ▸ a.placement.dispatchLink ▸ hit))

def StageValue {base : Val} (c : Caller base) (s : Cpu) (i : Fin fieldStages.size) (corrected : Bool) :
    PointEncode.Encoding :=
  (stageAt i).operation.value (slotValue c s (leftSlot i corrected)) (slotValue c s (rightSlot i))

theorem FieldOperation.powerIndex (i : Fin fieldStages.size) (isPow : (stageAt i).operation = .pow) :
    i.val = 9 := by fin_cases i <;> first | rfl | contradiction

theorem Admission.powerExponent {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events)
    (kind : (stageAt i).operation = .pow)
    (bounded : EthLib.Base.ByteOrder.ofLE (slotValue c s (.literal exponentOffset)) < 2^255) :
    exponentValue (entered i s) < 2^255 := by
  have binary : (stageAt i).operation ≠ .freeze := by rw [kind]; decide
  have eq : rightSlot i = .literal exponentOffset := by
    have cursor := FieldOperation.powerIndex i kind
    simp [rightSlot, cursor]
  change EthLib.Base.ByteOrder.ofLE (fieldAt (entered i s) ((entered i s).regs.get .rsi)) < _
  rw [a.right binary]
  change EthLib.Base.ByteOrder.ofLE (slotValue c (entered i s) (rightSlot i)) < _
  rw [
    a.keepsSlot (rightSlot i) (validSlots i k).2.1, eq]
  exact bounded

structure StageExecution {base : Val} (c : Caller base) (s out : Cpu) (i : Fin fieldStages.size)
    (k : Bool) (events : List Event) : Prop where
  path : NativePath base c.clipped s events out
  observations : ∃ first second, events = first ++ second ∧ Admission c s i k first ∧
    ChildTrace base (stageAt i).operation (entered i s) second
  bound : events.length ≤ childInstructionBound + 8
  placement : Placement base c out
  pc : out.rip = (stageAt i).resume base
  status : out.regs.get .rax = 0
  value : slotValue c out (destinationSlot i) = StageValue c s i k
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = s.regs.get (savedReg j)
  frame : ∀ p, ¬((destinationSlot i).area c).Contains p → ¬(workSlice c 0 240).Contains p →
    out.mem.read p = s.mem.read p

theorem Admission.finish {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {dispatchEvents : List Event} (a : Admission c s i k dispatchEvents)
    {out : Cpu} {childEvents : List Event} {scratch : Val → Prop}
    (result : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
      ((destinationSlot i).area c).base (StageValue c s i k) scratch)
    (write : ∀ p, scratch p → (workSlice c 0 240).Contains p) :
    ∃ events, StageExecution c s out i k events := by
  obtain ⟨chain, bound, place, pc, status, bytes, saved, keeps⟩ := c.childEffect a result write
  exact ⟨dispatchEvents ++ childEvents, ⟨chain, ⟨dispatchEvents, childEvents, rfl, a, result.trace⟩, bound, place, pc, status, bytes, saved, keeps⟩⟩

theorem Admission.valueBinary {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events)
    (binary : (stageAt i).operation ≠ .freeze) :
    (stageAt i).operation.value (fieldAt (entered i s) ((entered i s).regs.get .rdi))
      (fieldAt (entered i s) ((entered i s).regs.get .rsi)) = StageValue c s i k := by
  rw [a.left, a.right binary]
  change (stageAt i).operation.value (slotValue c (entered i s) (leftSlot i k))
    (slotValue c (entered i s) (rightSlot i)) = _
  rw [a.keepsSlot _ (validSlots i k).1, a.keepsSlot _ (validSlots i k).2.1]
  rfl


private theorem nestedInWork {base : Val} (c : Caller base) {lo n : Nat} (fit : lo + n ≤ 240)
    (positive : 0 < n) (p : Val) (write : (workSlice c lo n).Contains p) :
    (workSlice c 0 240).Contains p := by
  let cut := Crypto.Ed25519.PointEncode.ARM64.slice
  have work : (workSlice c 0 240).Valid :=
    Crypto.Ed25519.PointEncode.ARM64.slice_valid c.storageValid (by decide : 0 + 240 ≤ 648) (by decide)
  have here : (cut (workSlice c 0 240) lo n).Contains p := by
    simpa [cut, workSlice, Crypto.Ed25519.PointEncode.ARM64.slice] using write
  exact slice_inside work fit positive p here

theorem StageExecution.paired {base : Val} {c d : Caller base} {s t u v : Cpu}
    {i : Fin fieldStages.size} {k : Bool} {a b : List Event}
    (one : StageExecution c s u i k a) (other : StageExecution d t v i k b)
    (pcS : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (pcT : t.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (sp : c.cpu.regs.get .rsp = d.cpu.regs.get .rsp)
    (output : c.cpu.regs.get .rsi = d.cpu.regs.get .rsi)
    (exponent : (stageAt i).operation = .pow →
      slotValue c s (.literal exponentOffset) = slotValue d t (.literal exponentOffset)) :
    a = b := by
  obtain ⟨first, tail, rfl, ls, lc⟩ := one.observations
  obtain ⟨second, rest, rfl, rs, rc⟩ := other.observations
  have sameSlot (slot : Slot) : (slot.area c).base = (slot.area d).base := by
    cases slot <;> simp [Slot.area, Crypto.Ed25519.PointEncode.ARM64.slice, storage, callerOutput, sp, output]
  have sameStack : s.regs.get .rsp = t.regs.get .rsp :=
    ls.placement.stack.trans ((congrArg (· - 408#64) sp).trans rs.placement.stack.symm)
  have head : first = second := ls.dispatch.observations.trans
    ((dispatchObservations_paired i ls.placement.live rs.placement.live pcS pcT sameStack).trans rs.dispatch.observations.symm)
  have childPublic : ChildPublic (stageAt i).operation (entered i s) (entered i t) := by
    refine ⟨ls.dispatch.pc.trans rs.dispatch.pc.symm,
      ls.dispatch.stack.trans ((congrArg (· - 8#64) sameStack).trans rs.dispatch.stack.symm),
      ls.left.trans ((sameSlot _).trans rs.left.symm), ?_, ?_, ?_⟩
    · by_cases freeze : (stageAt i).operation = .freeze
      · exact (ls.destFreeze freeze).trans ((sameSlot _).trans (rs.destFreeze freeze).symm)
      · exact (ls.right freeze).trans ((sameSlot _).trans (rs.right freeze).symm)
    · intro binary
      exact (ls.destBinary binary).trans ((sameSlot _).trans (rs.destBinary binary).symm)
    · intro pow
      have binary : (stageAt i).operation ≠ .freeze := by rw [pow]; decide
      have right : rightSlot i = .literal exponentOffset := by
        have cursor := FieldOperation.powerIndex i pow
        simp [rightSlot, cursor]
      unfold exponentValue
      change EthLib.Base.ByteOrder.ofLE (fieldAt (entered i s) ((entered i s).regs.get .rsi)) =
        EthLib.Base.ByteOrder.ofLE (fieldAt (entered i t) ((entered i t).regs.get .rsi))
      rw [ls.right binary, rs.right binary]
      change EthLib.Base.ByteOrder.ofLE (slotValue c (entered i s) (rightSlot i)) =
        EthLib.Base.ByteOrder.ofLE (slotValue d (entered i t) (rightSlot i))
      rw [ls.keepsSlot _ (validSlots i k).2.1, rs.keepsSlot _ (validSlots i k).2.1, right, exponent pow]
  have returns (pow : (stageAt i).operation = .pow) : (stageAt i).resume base = base + 424#64 := by
    have cursor := FieldOperation.powerIndex i pow
    have selected : i = ⟨9, by decide⟩ := Fin.ext cursor
    subst i
    rfl
  rw [head, lc.paired rc childPublic (fun h => ls.dispatch.link.trans (returns h))
    (fun h => rs.dispatch.link.trans (returns h))]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem executeStage {base : Val} {c : Caller base} {s : Cpu} (i : Fin fieldStages.size)
    (placement : Placement base c s) (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC)
    (corrected : Bool) (selected : i.val = 19 → LiteralSelected s c corrected)
    (bounded : EthLib.Base.ByteOrder.ofLE (slotValue c s (.literal exponentOffset)) < 2^255) :
    ∃ out events, StageExecution c s out i corrected events := by
  obtain ⟨dispatchEvents, a⟩ := admitDispatch i placement pc corrected selected
  cases op : (stageAt i).operation with
  | mul =>
    have binary : (stageAt i).operation ≠ .freeze := by rw [op]; decide
    let call := a.mulCall op
    obtain ⟨out, childEvents, child⟩ := serialMultiply call
    have direct : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
        ((entered i s).regs.get .rdx)
        ((stageAt i).operation.value (fieldAt (entered i s) ((entered i s).regs.get .rdi))
          (fieldAt (entered i s) ((entered i s).regs.get .rsi))) (fun p => (Crypto.Ed25519.FeMul.X86_64.scratchRegion (entered i s)).Contains p) := by
      rw [op]
      exact child
    rw [a.destBinary binary, a.valueBinary binary] at direct
    obtain ⟨events, made⟩ := a.finish direct (by
      intro p write
      have rel := a.mulScratch
      rw [rel] at write
      exact nestedInWork c (by decide : 160 + 72 ≤ 240) (by decide) p write)
    exact ⟨out, events, made⟩
  | add =>
    have binary : (stageAt i).operation ≠ .freeze := by rw [op]; decide
    let call := a.addCall op
    obtain ⟨out, childEvents, child⟩ := serialAdd call
    have direct : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
        ((entered i s).regs.get .rdx)
        ((stageAt i).operation.value (fieldAt (entered i s) ((entered i s).regs.get .rdi))
          (fieldAt (entered i s) ((entered i s).regs.get .rsi))) (fun p => False) := by
      rw [op]
      exact child
    rw [a.destBinary binary, a.valueBinary binary] at direct
    obtain ⟨events, made⟩ := a.finish direct (fun p h => False.elim h)
    exact ⟨out, events, made⟩
  | sub =>
    have binary : (stageAt i).operation ≠ .freeze := by rw [op]; decide
    let call := a.subCall op
    obtain ⟨out, childEvents, child⟩ := serialSub call
    have direct : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
        ((entered i s).regs.get .rdx)
        ((stageAt i).operation.value (fieldAt (entered i s) ((entered i s).regs.get .rdi))
          (fieldAt (entered i s) ((entered i s).regs.get .rsi))) (fun p => False) := by
      rw [op]
      exact child
    rw [a.destBinary binary, a.valueBinary binary] at direct
    obtain ⟨events, made⟩ := a.finish direct (fun p h => False.elim h)
    exact ⟨out, events, made⟩
  | pow =>
    have binary : (stageAt i).operation ≠ .freeze := by rw [op]; decide
    let call := a.powerCall op (a.powerExponent op bounded)
    obtain ⟨out, childEvents, child⟩ := serialPower call
    have moved := child.path.widen (b := c.clipped) ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
    have linked : ChildResult base c.clipped (entered i s) out childEvents .pow
        ((entered i s).regs.get .rdx)
        (Crypto.Ed25519.FePow.foldedReference (fieldAt (entered i s) ((entered i s).regs.get .rdi))
          (fieldAt (entered i s) ((entered i s).regs.get .rsi)))
        (fun p => (Crypto.Ed25519.FePow.X86_64.stackArea (entered i s)).Contains p) :=
      ⟨moved, child.trace, child.bound, child.bytes, child.live, child.status, child.stack, child.returned, child.registers, child.writes⟩
    have direct : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
        ((entered i s).regs.get .rdx)
        ((stageAt i).operation.value (fieldAt (entered i s) ((entered i s).regs.get .rdi))
          (fieldAt (entered i s) ((entered i s).regs.get .rsi))) (fun p => (Crypto.Ed25519.FePow.X86_64.stackArea (entered i s)).Contains p) := by
      rw [op]
      exact linked
    rw [a.destBinary binary, a.valueBinary binary] at direct
    obtain ⟨events, made⟩ := a.finish direct (by
      intro p write
      have rel := a.powerScratch
      rw [rel] at write
      exact nestedInWork c (by decide : 0 + 232 ≤ 240) (by decide) p write)
    exact ⟨out, events, made⟩
  | freeze =>
    let call := a.freezeCall op
    obtain ⟨out, childEvents, child⟩ := serialFreeze call
    have direct : ChildResult base c.clipped (entered i s) out childEvents (stageAt i).operation
        ((entered i s).regs.get .rsi) (PointDecode.freeze (fieldAt (entered i s) ((entered i s).regs.get .rdi)))
        (fun _ => False) := op.symm ▸ child
    have value : PointDecode.freeze (fieldAt (entered i s) ((entered i s).regs.get .rdi)) =
        StageValue c s i corrected := by
      unfold StageValue
      rw [op, a.left]
      change PointDecode.freeze (slotValue c (entered i s) (leftSlot i corrected)) =
        PointDecode.freeze (slotValue c s (leftSlot i corrected))
      rw [a.keepsSlot _ (validSlots i corrected).1]
    rw [a.destFreeze op, value] at direct
    obtain ⟨events, made⟩ := a.finish direct (fun p h => False.elim h)
    exact ⟨out, events, made⟩

end Crypto.Ed25519.PointDecode.X86_64
