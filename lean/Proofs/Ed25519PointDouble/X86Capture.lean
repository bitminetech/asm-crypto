import Proofs.Ed25519PointDouble.X86Call
import Proofs.Ed25519PublicKey.X86SharedSnapshot
import Proofs.Ed25519PointEncode.X86PowerMemory

namespace Crypto.Ed25519.PointDouble.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess seedDecode)
open Crypto.Ed25519.PointEncode.X86_64 (encoderMov argumentMove)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText observedDataGrants
  observedGrants_append snapshotWords snapshotLength snapshotWords_admitted SnapshotWordControl
  snapshotWords_keepsRegister snapshotWords_frame SnapshotSourceDisjoint snapshotWords_word snapshotSourceWord)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 16000
set_option maxHeartbeats 2600000

def pointerCode := [encoderMov .rbx .rsi] ++ snapshotWords .rdi 0 16

def pointersSet (s : Cpu) := step (encoderMov .rbx .rsi) (saved s)
def captured (s : Cpu) := run (snapshotWords .rdi 0 16) (pointersSet s)

theorem entryShape : entryCode = saveCode ++ pointerCode := rfl

theorem pointersLayout {base : Val} (c : Invocation base) :
    (pointersSet c.cpu).rip = base + 20#64 ∧ (pointersSet c.cpu).ms = none ∧
      (pointersSet c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 440#64 ∧
      (pointersSet c.cpu).regs.get .rdi = (inputRegion c.cpu).base ∧
      (pointersSet c.cpu).regs.get .rbx = (outputRegion c.cpu).base ∧
      (pointersSet c.cpu).mem = (saved c.cpu).mem := by
  have l := saved_layout c
  unfold pointersSet
  rw [argumentMove _ .rbx .rsi l.2.1]
  refine ⟨?_, l.2.1, ?_, ?_, ?_, rfl⟩
  · rw [l.1, BitVec.add_assoc]
    rfl
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
    exact l.2.2.1
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
    exact l.2.2.2 .rdi (by decide)
  · rw [Regs.get_set_same]
    exact l.2.2.2 .rsi (by decide)


theorem snapshotAreaBase (s : Cpu) : (slice (stackRegion s) 80 128).base = s.regs.get .rsp - 440#64 := by
  change s.regs.get .rsp - 520#64 + 80#64 = _
  bv_omega

theorem captureGrant {base : Val} (c : Invocation base) :
    observedDataGrants c.auth (snapshotWords .rdi 0 16) (pointersSet c.cpu) ∧
    SnapshotWordControl .rdi (pointersSet c.cpu) (captured c.cpu) (snapshotLength 0 16) := by
  have layout := pointersLayout c
  refine snapshotWords_admitted _ c.auth .rdi 0 16 (by decide) layout.2.1 ?_ ?_
  · rintro i hi p ⟨j, hj, rfl⟩
    change j < 8 at hj
    rw [layout.2.2.2.1, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := caller_region_contains_offset _ c.inputFits (8 * i + j) (by change 8 * i + j < 128; omega)
    exact ⟨c.addresses _ (.inl (.inr (.inr (.inr h)))), c.inputRead _ h⟩
  · rintro i hi p ⟨j, hj, rfl⟩
    change j < 8 at hj
    rw [layout.2.2.1, ← snapshotAreaBase, Nat.zero_add, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := caller_region_contains_offset _ (slice_valid c.stackValid (by decide : 80 + 128 ≤ 520) (by decide))
      (8 * i + j) (by change 8 * i + j < 128; omega)
    have stack := slice_inside c.stackValid (by decide : 80 + 128 ≤ 520) (by decide) _ h
    exact ⟨c.addresses _ (.inr (.inl stack)), c.stackWrite _ stack⟩

theorem snapshotPlacement {base : Val} (c : Invocation base) :
    MachineSeedAccess seedDecode instructions base c.auth (saved c.cpu) pointerCode := by
  have layout := saved_layout c
  have grants : observedDataGrants c.auth [encoderMov .rbx .rsi] (saved c.cpu) := by
    simp [observedDataGrants, encoderMov, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  have whole := (observedGrants_append [encoderMov .rbx .rsi] (snapshotWords .rdi 0 16) c.auth (saved c.cpu)).mpr
    ⟨grants, (captureGrant c).1⟩
  exact fragmentPlacement_fromText (show checkedFragment seedDecode instructions 17 pointerCode = true by decide +kernel)
    layout.1 (fragment_keepsText (saved_placement c) c.wrapperCode c.code) c.wrapperCode whole (captureGrant c).2.running

theorem capturedRegs {base : Val} (c : Invocation base) :
    (captured c.cpu).rip = base + BitVec.ofNat 64 (callStart ⟨0, by decide⟩) ∧
      (captured c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 440#64 ∧
      (captured c.cpu).regs.get .rbx = (outputRegion c.cpu).base ∧
      (captured c.cpu).ms = none := by
  have q := pointersLayout c
  have g := (captureGrant c).2
  exact ⟨by rw [g.pc, q.1, BitVec.add_assoc]; rfl, g.stack.trans q.2.2.1,
    g.destination.trans q.2.2.2.2.1, g.running⟩

theorem savedOutside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (saved c.cpu).mem.read p = c.cpu.mem.read p := by
  have sliceBase : (slice (stackRegion c.cpu) 472 48).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 520#64 + 472#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have fit : 472 + 48 ≤ 520 := by decide
  have gap := caller_outside_delta _ (slice_valid c.stackValid fit (by decide)) p
    (fun hit => outside (slice_inside c.stackValid fit (by decide) p hit))
  rw [sliceBase] at gap
  rw [saved_effect c, (entered_caller_state c.cpu 392#64 7).2.2.2, ← frame_saved_memory .entry c.cpu]
  exact frame_saved_outside .entry c.cpu p gap

theorem captureApart {base : Val} (c : Invocation base) :
    SnapshotSourceDisjoint (pointersSet c.cpu) .rdi 0 16 := by
  intro i j
  have q := pointersLayout c
  rw [q.2.2.1, q.2.2.2.1, BitVec.add_zero, ← snapshotAreaBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have input := caller_region_contains_offset _ c.inputFits (8 * i.val + j.val)
    (by change 8 * i.val + j.val < 128; have := i.isLt; have := j.isLt; omega)
  have fit : 80 + 128 ≤ 520 := by decide
  have gap := caller_outside_delta _ (slice_valid c.stackValid fit (by decide)) _
    (fun hit => c.stackShared _ (slice_inside c.stackValid fit (by decide) _ hit) (.inr (.inr (.inr input))))
  change 128 ≤ _ at gap
  have := i.isLt
  omega

theorem capturedWord {base : Val} (c : Invocation base) (i : Fin 16) :
    (captured c.cpu).mem.readSize .q
      ((captured c.cpu).regs.get .rsp + BitVec.ofNat 64 (8 * i.val)) =
    c.cpu.mem.readSize .q ((inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
  have h := snapshotWords_word (pointersSet c.cpu) .rdi 0 16 (pointersLayout c).2.1 (by decide)
    (captureApart c) (by decide) i
  have eq : (captured c.cpu).regs.get .rsp = (pointersSet c.cpu).regs.get .rsp := (captureGrant c).2.stack
  rw [eq]
  simp only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] at h
  change (run (snapshotWords .rdi 0 16) (pointersSet c.cpu)).mem.readSize .q _ = _
  rw [h, snapshotSourceWord, (pointersLayout c).2.2.2.1, (pointersLayout c).2.2.2.2.2]
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  have input := caller_region_contains_offset _ c.inputFits (8 * i.val + j.val)
    (by change 8 * i.val + j.val < 128; have := i.isLt; have := j.isLt; omega)
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  have outside : ¬(stackRegion c.cpu).Contains ((inputRegion c.cpu).base + BitVec.ofNat 64 (8 * i.val+j.val)) :=
    fun hit => c.stackShared _ hit (.inr (.inr (.inr input)))
  simp only [byteView, Arm64.Memory.ofFn, savedOutside c _ outside]

end Crypto.Ed25519.PointDouble.X86_64
