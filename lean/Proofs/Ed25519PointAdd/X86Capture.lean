import Proofs.Ed25519PointAdd.X86Call
import Proofs.Ed25519PublicKey.X86SharedSnapshot
import Proofs.Ed25519PointEncode.X86PowerMemory

namespace Crypto.Ed25519.PointAdd.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read byteView_read64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.SHA512Block.X86_64 (MachineSeedAccess seedDecode)
open Crypto.Ed25519.PointEncode.X86_64 (encoderMov argumentMove)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText observedDataGrants
  observedGrants_append snapshotWords snapshotLength snapshotWords_admitted SnapshotWordControl
  snapshotWords_keepsRegister snapshotWords_frame SnapshotSourceDisjoint snapshotWords_word snapshotSourceWord)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.Poly1305.X86_64 (entered_caller_state)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)

set_option maxRecDepth 16000
set_option maxHeartbeats 3200000

def readReg (right : Bool) : GPR := if right then .rsi else .rdi
def readArea (s : Cpu) (right : Bool) : Region := if right then rightRegion s else inputRegion s
def copyOffset (right : Bool) : Nat := if right then 128 else 0
def copyCode (right : Bool) := snapshotWords (readReg right) (copyOffset right) 16
def pointerCode := [encoderMov .rbx .rdx] ++ (copyCode false ++ copyCode true)

def pointersSet (s : Cpu) := step (encoderMov .rbx .rdx) (saved s)
def copiedLeft (s : Cpu) := run (copyCode false) (pointersSet s)
def captured (s : Cpu) := run (copyCode true) (copiedLeft s)

theorem entryShape : entryCode = saveCode ++ pointerCode := rfl

theorem pointersLayout {base : Val} (c : Invocation base) :
    (pointersSet c.cpu).rip = base + 20#64 ∧ (pointersSet c.cpu).ms = none ∧
      (pointersSet c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 632#64 ∧
      (pointersSet c.cpu).regs.get .rbx = (outputRegion c.cpu).base ∧
      (pointersSet c.cpu).mem = (saved c.cpu).mem ∧
      ∀ right, (pointersSet c.cpu).regs.get (readReg right) = (readArea c.cpu right).base := by
  have l := saved_layout c
  unfold pointersSet
  rw [argumentMove _ .rbx .rdx l.2.1]
  refine ⟨?_, l.2.1, ?_, ?_, rfl, ?_⟩
  · rw [l.1, BitVec.add_assoc]
    rfl
  · rw [Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp)]
    exact l.2.2.1
  · rw [Regs.get_set_same]
    exact l.2.2.2 .rdx (by decide)
  · intro right
    cases right
    · rw [show readReg false = .rdi from rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rdi)]
      exact l.2.2.2 .rdi (by decide)
    · rw [show readReg true = .rsi from rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi)]
      exact l.2.2.2 .rsi (by decide)

theorem copyAreaBase (s : Cpu) (right : Bool) :
    (slice (stackRegion s) (80 + copyOffset right) 128).base =
      s.regs.get .rsp - 632#64 + BitVec.ofNat 64 (copyOffset right) := by
  change s.regs.get .rsp - 712#64 + BitVec.ofNat 64 (80 + copyOffset right) = _
  rw [BitVec.ofNat_add]
  bv_omega

theorem copyGrant {base : Val} (c : Invocation base) (right : Bool) (s : Cpu)
    (live : s.ms = none) (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64)
    (src : s.regs.get (readReg right) = (readArea c.cpu right).base) :
    observedDataGrants c.auth (copyCode right) s ∧
    SnapshotWordControl (readReg right) s (run (copyCode right) s) (snapshotLength (copyOffset right) 16) := by
  refine snapshotWords_admitted _ c.auth (readReg right) (copyOffset right) 16
    (by cases right <;> decide) live ?_ ?_
  · rintro i hi p ⟨j, hj, rfl⟩
    change j < 8 at hj
    rw [src, BitVec.add_assoc, ← BitVec.ofNat_add]
    cases right
    · have h := caller_region_contains_offset _ c.inputFits (8 * i + j) (by change 8 * i+j < 128; omega)
      exact ⟨c.addresses _ (.inl (.inr (.inr (.inr (.inl h))))), c.inputRead _ h⟩
    · have h := caller_region_contains_offset _ c.rightFits (8 * i + j) (by change 8 * i+j < 128; omega)
      exact ⟨c.addresses _ (.inl (.inr (.inr (.inr (.inr (.inl h)))))), c.rightRead _ h⟩
  · rintro i hi p ⟨j, hj, rfl⟩
    change j < 8 at hj
    have fit : 80 + copyOffset right + 128 ≤ 712 := by cases right <;> decide
    rw [sp, BitVec.ofNat_add (x := copyOffset right), ← BitVec.add_assoc, ← copyAreaBase, BitVec.add_assoc, ← BitVec.ofNat_add]
    have h := caller_region_contains_offset _ (slice_valid c.stackValid fit (by decide))
      (8 * i+j) (by change 8 * i+j < 128; omega)
    have stack := slice_inside c.stackValid fit (by decide) _ h
    exact ⟨c.addresses _ (.inr (.inl stack)), c.stackWrite _ stack⟩

theorem leftGrant {base : Val} (c : Invocation base) :
    observedDataGrants c.auth (copyCode false) (pointersSet c.cpu) ∧
    SnapshotWordControl .rdi (pointersSet c.cpu) (copiedLeft c.cpu) (snapshotLength 0 16) :=
  let h := pointersLayout c
  copyGrant c false _ h.2.1 h.2.2.1 (h.2.2.2.2.2 false)

theorem rightSource {base : Val} (c : Invocation base) :
    (copiedLeft c.cpu).regs.get .rsi = (rightRegion c.cpu).base :=
  (snapshotWords_keepsRegister (pointersSet c.cpu) .rdi 0 (pointersLayout c).2.1 .rsi (by decide) 16).1.trans
    ((pointersLayout c).2.2.2.2.2 true)

theorem rightGrant {base : Val} (c : Invocation base) :
    observedDataGrants c.auth (copyCode true) (copiedLeft c.cpu) ∧
    SnapshotWordControl .rsi (copiedLeft c.cpu) (captured c.cpu) (snapshotLength 128 16) :=
  let h := leftGrant c
  copyGrant c true _ h.2.running (h.2.stack.trans (pointersLayout c).2.2.1) (rightSource c)

theorem snapshotPlacement {base : Val} (c : Invocation base) :
    MachineSeedAccess seedDecode instructions base c.auth (saved c.cpu) pointerCode := by
  have layout := saved_layout c
  have grants : observedDataGrants c.auth [encoderMov .rbx .rdx] (saved c.cpu) := by
    simp [observedDataGrants, encoderMov, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  have data := (observedGrants_append (copyCode false) (copyCode true) c.auth (pointersSet c.cpu)).mpr
    ⟨(leftGrant c).1, (rightGrant c).1⟩
  have whole := (observedGrants_append [encoderMov .rbx .rdx] (copyCode false ++ copyCode true) c.auth (saved c.cpu)).mpr
    ⟨grants, (by simpa only [run, List.foldl_cons, List.foldl_nil, pointersSet] using data)⟩
  have running : (run pointerCode (saved c.cpu)).ms = none := by
    simpa only [pointerCode, captured, copiedLeft, pointersSet, run, List.foldl_append, List.foldl_cons, List.foldl_nil]
      using (rightGrant c).2.running
  exact fragmentPlacement_fromText (show checkedFragment seedDecode instructions 17 pointerCode = true by decide +kernel)
    layout.1 (fragment_keepsText (saved_placement c) c.wrapperCode c.code) c.wrapperCode whole running

theorem capturedRegs {base : Val} (c : Invocation base) :
    (captured c.cpu).rip = base + BitVec.ofNat 64 (callStart ⟨0, by decide⟩) ∧
      (captured c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 632#64 ∧
      (captured c.cpu).regs.get .rbx = (outputRegion c.cpu).base ∧
      (captured c.cpu).ms = none := by
  have q := pointersLayout c
  have p := (leftGrant c).2
  have h := (rightGrant c).2
  exact ⟨by rw [h.pc, p.pc, q.1, BitVec.add_assoc, BitVec.add_assoc]; rfl,
    h.stack.trans (p.stack.trans q.2.2.1), h.destination.trans (p.destination.trans q.2.2.2.1), h.running⟩

theorem savedOutside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (saved c.cpu).mem.read p = c.cpu.mem.read p := by
  have sliceBase : (slice (stackRegion c.cpu) 664 48).base = savedBase c.cpu := by
    change c.cpu.regs.get .rsp - 712#64 + 664#64 = c.cpu.regs.get .rsp - 48#64
    bv_omega
  have fit : 664 + 48 ≤ 712 := by decide
  have gap := caller_outside_delta _ (slice_valid c.stackValid fit (by decide)) p
    (fun hit => outside (slice_inside c.stackValid fit (by decide) p hit))
  rw [sliceBase] at gap
  rw [saved_effect c, (entered_caller_state c.cpu 584#64 7).2.2.2, ← frame_saved_memory .entry c.cpu]
  exact frame_saved_outside .entry c.cpu p gap

theorem copyMemoryFrame {base : Val} (c : Invocation base) (right : Bool) (s : Cpu)
    (live : s.ms = none) (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64) (p : Val)
    (outside : ¬(slice (stackRegion c.cpu) (80 + copyOffset right) 128).Contains p) :
    (run (copyCode right) s).mem.read p = s.mem.read p := by
  have fit : 80 + copyOffset right + 128 ≤ 712 := by cases right <;> decide
  have support := slice_valid c.stackValid fit (by decide)
  have gap := caller_outside_delta _ support p outside
  rw [copyAreaBase] at gap
  change 128 ≤ _ at gap
  have frame := snapshotWords_frame s (readReg right) (copyOffset right) 16 live p (fun i hi => by
    rw [sp, BitVec.ofNat_add, ← BitVec.add_assoc]
    let delta := p - (c.cpu.regs.get .rsp - 632#64 + BitVec.ofNat 64 (copyOffset right))
    have wide : (BitVec.ofNat 64 (8 * i)).toNat = 8 * i := by
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    have fits : BitVec.ofNat 64 (8 * i) ≤ delta := by
      change (BitVec.ofNat 64 (8 * i)).toNat ≤ delta.toNat
      rw [wide]
      exact Nat.le_trans (by omega) gap
    rw [← BitVec.sub_sub, BitVec.toNat_sub_of_le fits, wide]
    change 128 ≤ delta.toNat at gap
    omega)
  exact congrArg (fun cell => (cell.map Prod.snd).getD 0#8) frame

theorem capturedOutside {base : Val} (c : Invocation base) (p : Val)
    (outside : ¬(stackRegion c.cpu).Contains p) :
    (captured c.cpu).mem.read p = c.cpu.mem.read p := by
  have q := pointersLayout c
  have l := (leftGrant c).2
  exact (copyMemoryFrame c true _ l.running (l.stack.trans q.2.2.1) p
    (fun hit => outside (slice_inside c.stackValid (by change _ ≤ 712; decide) (by decide) p hit))).trans
    ((copyMemoryFrame c false _ q.2.1 q.2.2.1 p
      (fun hit => outside (slice_inside c.stackValid (by change _ ≤ 712; decide) (by decide) p hit))).trans
      (by rw [q.2.2.2.2.1]; exact savedOutside c p outside))

theorem copyApart {base : Val} (c : Invocation base) (right : Bool) (s : Cpu)
    (sp : s.regs.get .rsp = c.cpu.regs.get .rsp - 632#64)
    (src : s.regs.get (readReg right) = (readArea c.cpu right).base) :
    SnapshotSourceDisjoint s (readReg right) (copyOffset right) 16 := by
  unfold SnapshotSourceDisjoint
  intro i j
  rw [src, sp, ← copyAreaBase, BitVec.add_assoc, ← BitVec.ofNat_add]
  have atArea : (readArea c.cpu right).Valid := by cases right; exact c.inputFits; exact c.rightFits
  have size : (readArea c.cpu right).bytes = 128 := by cases right <;> rfl
  have input := caller_region_contains_offset _ atArea (8 * i.val + j.val)
    (by rw [size]; have := i.isLt; have := j.isLt; omega)
  have covered : shared base c.cpu ((readArea c.cpu right).base + BitVec.ofNat 64 (8 * i.val + j.val)) := by
    cases right
    · exact .inr (.inr (.inr (.inl input)))
    · exact .inr (.inr (.inr (.inr (.inl input))))
  have fit : 80 + copyOffset right + 128 ≤ 712 := by cases right <;> decide
  have apart := caller_outside_delta _ (slice_valid c.stackValid fit (by decide)) _
    (fun hit => c.stackShared _ (slice_inside c.stackValid fit (by decide) _ hit) covered)
  change 128 ≤ _ at apart
  have := i.isLt
  omega

theorem keepsMemoryWord (s t : Cpu) (p : Val)
    (same : ∀ j : Fin 8, t.mem.read (p + BitVec.ofNat 64 j.val) = s.mem.read (p + BitVec.ofNat 64 j.val)) :
    t.mem.readSize .q p = s.mem.readSize .q p := by
  rw [byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro j
  simp only [byteView, Arm64.Memory.ofFn, same j]

attribute [local irreducible] X86.run

theorem capturedWord {base : Val} (c : Invocation base) (right : Bool) (i : Fin 16) :
    (captured c.cpu).mem.readSize .q
      ((captured c.cpu).regs.get .rsp + BitVec.ofNat 64 (copyOffset right) + BitVec.ofNat 64 (8 * i.val)) =
    c.cpu.mem.readSize .q ((readArea c.cpu right).base + BitVec.ofNat 64 (8 * i.val)) := by
  let q := pointersLayout c
  let left := (leftGrant c).2
  let r := (rightGrant c).2
  have spill : (pointersSet c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 632#64 := q.2.2.1
  have midSP := left.stack.trans spill
  have live : (pointersSet c.cpu).ms = none := q.2.1
  have bytes (side : Bool) (j : Fin 8) :
      (readArea c.cpu side).Contains ((readArea c.cpu side).base +
          BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have valid : (readArea c.cpu side).Valid := by cases side; exact c.inputFits; exact c.rightFits
    have size : (readArea c.cpu side).bytes = 128 := by cases side <;> rfl
    apply caller_region_contains_offset _ valid
    rw [size]
    have := i.isLt
    have := j.isLt
    omega
  cases right
  · let p := (pointersSet c.cpu).regs.get .rsp + BitVec.ofNat 64 (8 * i.val)
    have atLeft :=
      snapshotWords_word (pointersSet c.cpu) .rdi 0 16 live (by decide)
        (copyApart c false _ spill (q.2.2.2.2.2 false)) (by decide) i
    have leftPtr : (pointersSet c.cpu).regs.get .rdi = (readArea c.cpu false).base := q.2.2.2.2.2 false
    change (copiedLeft c.cpu).mem.readSize .q
      ((pointersSet c.cpu).regs.get .rsp + BitVec.ofNat 64 0 + BitVec.ofNat 64 (8 * i.val)) = _ at atLeft
    rw [show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero, snapshotSourceWord, leftPtr] at atLeft
    have eq : (captured c.cpu).mem.readSize .q p = (copiedLeft c.cpu).mem.readSize .q p := by
      apply keepsMemoryWord
      intro j
      exact copyMemoryFrame c true _ left.running midSP _ (fun hit => by
        have address : p + BitVec.ofNat 64 j.val =
            (slice (stackRegion c.cpu) 80 128).base + BitVec.ofNat 64 (8 * i.val + j.val) := by
          unfold p
          have geom : (slice (stackRegion c.cpu) 80 128).base = c.cpu.regs.get .rsp - 632#64 :=
            (copyAreaBase c.cpu false).trans (BitVec.add_zero _)
          rw [geom, spill, BitVec.add_assoc, ← BitVec.ofNat_add]
        have inLeft := caller_region_contains_offset _ (slice_valid c.stackValid (by decide : 80+128 ≤ 712) (by decide))
          (8 * i.val+j.val) (by change 8 * i.val+j.val < 128; have := i.isLt; have := j.isLt; omega)
        exact disjointSlices c.stackValid (by decide : 80+128 ≤ 712) (by decide : 208+128 ≤ 712)
          (by decide) (by decide) (by decide) _ ⟨address ▸ inLeft, hit⟩)
    have sp : (captured c.cpu).regs.get .rsp = (pointersSet c.cpu).regs.get .rsp :=
      r.stack.trans left.stack
    rw [sp, show copyOffset false = 0 by rfl, show BitVec.ofNat 64 0 = 0#64 by rfl, BitVec.add_zero]
    change (captured c.cpu).mem.readSize .q p = _
    calc
      _ = (copiedLeft c.cpu).mem.readSize .q p := eq
      _ = (pointersSet c.cpu).mem.readSize .q
        ((readArea c.cpu false).base + BitVec.ofNat 64 (8 * i.val)) := by
        exact atLeft
      _ = _ := ?_
    apply keepsMemoryWord
    intro j
    rw [q.2.2.2.2.1]
    exact savedOutside c _ (fun hit => c.stackShared _ hit (.inr (.inr (.inr (.inl (bytes false j))))))
  · have atRight :=
      snapshotWords_word (copiedLeft c.cpu) .rsi 128 16 left.running (by decide)
        (copyApart c true _ midSP (rightSource c)) (by decide) i
    have rightPtr : (copiedLeft c.cpu).regs.get .rsi = (readArea c.cpu true).base := rightSource c
    change (captured c.cpu).mem.readSize .q
      ((copiedLeft c.cpu).regs.get .rsp + BitVec.ofNat 64 128 + BitVec.ofNat 64 (8 * i.val)) = _ at atRight
    rw [snapshotSourceWord, rightPtr] at atRight
    rw [r.stack]
    change (captured c.cpu).mem.readSize .q _ = _
    calc
      _ = (copiedLeft c.cpu).mem.readSize .q
        ((readArea c.cpu true).base + BitVec.ofNat 64 (8 * i.val)) := by
        exact atRight
      _ = _ := ?_
    apply keepsMemoryWord
    intro j
    have outside : ¬(stackRegion c.cpu).Contains
        ((readArea c.cpu true).base + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) :=
      fun hit => c.stackShared _ hit (.inr (.inr (.inr (.inr (.inl (bytes true j))))))
    exact (copyMemoryFrame c false _ live spill _ (fun hit =>
      outside (slice_inside c.stackValid (by decide : 80+128 ≤ 712) (by decide) _ hit))).trans
      (by rw [q.2.2.2.2.1]; exact savedOutside c _ outside)

end Crypto.Ed25519.PointAdd.X86_64
