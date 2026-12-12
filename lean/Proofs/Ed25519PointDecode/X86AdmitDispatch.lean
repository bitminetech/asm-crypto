import Proofs.Ed25519PointDecode.X86StageGrants

namespace Crypto.Ed25519.PointDecode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.Keccak256 (byteLength)
open Crypto.X25519.Add (fieldRegion)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Ed25519.PointEncode.ARM64 (slice_valid slice_inside alignedOffset)

def FieldOperation.routine : FieldOperation → Routine
  | .mul => .mul
  | .add => .add
  | .sub => .sub
  | .pow => .pow
  | .freeze => .freeze

theorem FieldOperation.routineOffset (op : FieldOperation) : op.routine.offset = op.offset := by cases op <;> rfl

set_option maxRecDepth 16000 in
private theorem resumeFits : ∀ i : Fin fieldStages.size, (stageAt i).callPC + 5 < byteLength instructions := by
  decide +kernel

theorem Caller.codeCanonical {base : Val} (c : Caller base) (r : Routine) (j : Nat)
    (fit : j < byteLength r.image) : canonical (r.address base + BitVec.ofNat 64 j) = true :=
  (c.text r).code j fit |>.1

theorem Caller.resumeCanonical {base : Val} (c : Caller base) (i : Fin fieldStages.size) :
    canonical ((stageAt i).resume base) = true := by
  have hit := c.codeCanonical .decode _ (resumeFits i)
  simpa [Routine.address, Routine.offset, FieldStage.resume] using hit

def entered (i : Fin fieldStages.size) (s : Cpu) : Cpu := (stageAt i).enter s

structure Admission {base : Val} (c : Caller base) (s : Cpu) (i : Fin fieldStages.size)
    (corrected : Bool) (events : List Event) : Prop where
  placement : Placement base c s
  dispatch : DispatchResult base c.clipped s i events
  left : (entered i s).regs.get .rdi = ((leftSlot i corrected).area c).base
  right : (stageAt i).operation ≠ .freeze → (entered i s).regs.get .rsi = ((rightSlot i).area c).base
  destination : (entered i s).regs.get (destinationRegister i) = ((destinationSlot i).area c).base

theorem admitDispatch {base : Val} {c : Caller base} {s : Cpu} (i : Fin fieldStages.size)
    (placement : Placement base c s)
    (pc : s.rip = base + BitVec.ofNat 64 (stageAt i).startPC) (corrected : Bool)
    (selected : i.val = 19 → LiteralSelected s c corrected) :
    ∃ events, Admission c s i corrected events := by
  have bytes : loaded instructions base s := by
    simpa only [Routine.image, Routine.address, Routine.offset, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using placement.images .decode
  have grants : Crypto.Poly1305.X86_64.CodeAuthority instructions base c.clipped := by
    simpa only [Routine.image, Routine.address, Routine.offset, BitVec.ofNat_eq_ofNat, BitVec.add_zero] using c.text .decode
  have landing : canonical ((stageAt i).target base) = true := by
    let r := (stageAt i).operation.routine
    have positive : ∀ r : Routine, 0 < byteLength r.image := by intro r; cases r <;> decide +kernel
    have h := c.codeCanonical r 0 (positive r)
    simpa only [r, Routine.address, FieldOperation.routineOffset, BitVec.ofNat_eq_ofNat,
      BitVec.add_zero, FieldStage.target] using h
  have valid : (dispatchLink s).Valid := by
    rw [placement.dispatchLink]
    exact slice_valid c.storageValid (by decide : 232 + 8 ≤ 648) (by decide)
  obtain ⟨events, ran⟩ := dispatch i placement.live pc bytes grants landing valid (by
    rintro p ⟨j, fit, rfl⟩
    have own := caller_region_contains_offset _ valid j fit
    have found : (workSlice c 232 8).Contains ((s.regs.get .rsp - 8#64) + BitVec.ofNat 64 j) :=
      placement.dispatchLink ▸ own
    exact c.stackWritable (slice_inside c.storageValid (by decide : 232 + 8 ≤ 648) (by decide) _ found))
  obtain ⟨left, right, dst⟩ := argumentAreas c s placement i corrected selected
  refine ⟨events, ⟨placement, ran, (ran.registers _ (by decide)).trans left,
    fun h => (ran.registers _ (by decide)).trans (right h), (ran.registers _ ?_).trans dst⟩⟩
  unfold destinationRegister
  split <;> decide

theorem Admission.code {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) (r : Routine) :
    loaded r.image (r.address base) (entered i s) :=
  a.dispatch.path.keepsImage r (a.placement.images r)

theorem Admission.landing {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) {r : Routine}
    (kind : (stageAt i).operation.routine = r) : (entered i s).rip = r.address base := by
  rw [entered, a.dispatch.pc, FieldStage.target, Routine.address, ← kind, FieldOperation.routineOffset]

theorem Admission.link {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) :
    (⟨(entered i s).regs.get .rsp, 8⟩ : Region) = workSlice c 232 8 := by
  rw [entered, a.dispatch.stack]
  exact a.placement.dispatchLink

theorem Admission.stackAligned {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) :
    ((entered i s).regs.get .rsp).toNat % 16 = 8 := by
  rw [entered, a.dispatch.stack, a.placement.stack, frameBase, BitVec.sub_sub]
  simp only [BitVec.reduceAdd]
  have enough : 416#64 ≤ c.cpu.regs.get .rsp := by
    change 416 ≤ (c.cpu.regs.get .rsp).toNat
    have := c.stackFits
    omega
  rw [BitVec.toNat_sub_of_le enough]
  change ((c.cpu.regs.get .rsp).toNat - 416) % 16 = 8
  have := c.stackAligned
  have := c.stackFits
  omega

theorem Admission.returnCanonical {base : Val} {c : Caller base} {s : Cpu} {i : Fin fieldStages.size}
    {k : Bool} {events : List Event} (a : Admission c s i k events) :
    canonical ((entered i s).mem.readSize .q ((entered i s).regs.get .rsp)) = true := by
  rw [entered, a.dispatch.link]
  exact c.resumeCanonical i

theorem Caller.workRead {base : Val} (c : Caller base) {lo n : Nat} (fit : lo + n ≤ 648) (positive : 0 < n) :
    ∀ p, (workSlice c lo n).Contains p → canonical p = true ∧ c.clipped.readable p :=
  fun p h => c.stackReadable (slice_inside c.storageValid fit positive p h)

theorem Caller.workWrite {base : Val} (c : Caller base) {lo n : Nat} (fit : lo + n ≤ 648) (positive : 0 < n) :
    ∀ p, (workSlice c lo n).Contains p → canonical p = true ∧ c.clipped.writable p :=
  fun p h => c.stackWritable (slice_inside c.storageValid fit positive p h)

theorem Caller.codeAccess {base : Val} (c : Caller base) (r : Routine) :
    ∀ p, (r.area base).Contains p → canonical p = true ∧ c.clipped.executable p := by
  intro p ⟨lo, hi⟩
  let j := p.toNat - (r.address base).toNat
  have fit : j < byteLength r.image := by
    change (r.address base).toNat ≤ p.toNat at lo
    change p.toNat < (r.address base).toNat + byteLength r.image at hi
    omega
  have addr : p = r.address base + BitVec.ofNat 64 j := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    have value : (r.address base).toNat + j = p.toNat := by
      change (r.address base).toNat ≤ p.toNat at lo
      omega
    have bound := p.isLt
    rw [Nat.mod_eq_of_lt (by omega : j < 2^64), value, Nat.mod_eq_of_lt bound]
  rw [addr]
  exact (c.text r).code j fit

end Crypto.Ed25519.PointDecode.X86_64
