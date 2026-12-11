import Proofs.Ed25519PointDouble.RISCV64FieldReplay
import Proofs.Ed25519PointDouble.RISCV64Return

namespace Crypto.Ed25519.PointDouble.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.RISCV64.SailPort
open Crypto.Baseline
open Crypto.Poly1305.RISCV64
open Crypto.Ed25519.PublicKey.RISCV64 (CallerText BorrowedSailTrace BorrowedPhase observePolyCode observePolyCode_length)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.Ed25519.PointEncode.ARM64 (slice slice_valid slice_inside disjointSlices)
open Crypto.X25519.Add (fieldRegion)

set_option maxRecDepth 12000
set_option maxHeartbeats 1200000

attribute [local irreducible] callerEnter

def offset (n : Nat) : Nat :=
  if h : n < 14 then callStart ⟨n,h⟩ else 272

theorem offset_call (i : Cursor) : offset i.val = callStart i := by
  simp only [offset, dif_pos i.isLt]

theorem offset_return : offset 14 = 272 := by decide +kernel

theorem stage_end (i : Cursor) : stageEnd i = offset (i.val + 1) := by
  fin_cases i <;> decide +kernel

def SavedSlots (entry s : CPU) : Prop :=
  ∀ i : Fin 13, s.mem.read64 (savedBase entry + BitVec.ofNat 64 (8 * i.val)) =
    entry.reg (frameSlot i.val).register

structure AtIndex {base : Addr} (c : Invocation base) (n : Nat) (s : CPU) : Prop where
  pc : s.pc = base + BitVec.ofNat 64 (offset n)
  stack : s.reg 2#5 = reservedStack c.cpu 384
  out : s.reg 8#5 = (outputRegion c.cpu).base
  text : CallerText instructions base 304 s
  child : ∀ op, CallerText (childInstructions op) (childBase base op) (childRegion base op).bytes s
  read : ∀ p w, c.cpu.mem.canRead p w = true → s.mem.canRead p w = true
  perms : ∀ p, s.mem.perm p = c.cpu.mem.perm p
  saved : SavedSlots c.cpu s
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → s.reg r = c.cpu.reg r

theorem AtIndex.boundary {base : Addr} {c : Invocation base} {s : CPU} {i : Cursor}
    (entry : AtIndex c i.val s) : StageBoundary c s i :=
  ⟨entry.pc.trans (congrArg (fun n => base + BitVec.ofNat 64 n) (offset_call i)), entry.stack,
    entry.out, entry.text, entry.child, entry.read, entry.perms⟩

private theorem saved_mem (s : CPU) :
    (saved s).mem = (execute (callerEnter 384) s).mem := by
  unfold saved saveCode
  rw [execute_append]
  let t := execute (callerEnter 384) s
  change (execute [scalar (.add 8 0 11) 2] t).mem = t.mem
  generalize t = u
  rfl

theorem entrySaved (s : CPU) : SavedSlots s (saved s) := by
  intro i
  rw [saved_mem, (caller_enter_execution s 384).2.2]
  exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)

private def savedSlice (s : CPU) : Region := slice (stackRegion s) 448 104

private theorem savedAddr (s : CPU) : savedBase s = (savedSlice s).base := by
  change s.reg 2#5 - 112#64 = s.reg 2#5 - 560#64 + 448#64
  bv_omega

private theorem savedInside {base : Addr} (c : Invocation base) (i : Fin 13) (j : Fin 8) :
    (savedSlice c.cpu).Contains (savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  rw [savedAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ (slice_valid c.stack.ram.noWrap (by decide : 448 + 104 ≤ 560) (by decide))
  change 8 * i.val + j.val < 104
  have hi := i.isLt
  have hj := j.isLt
  omega

theorem capturedSaved {base : Addr} (c : Invocation base) : SavedSlots c.cpu (capturedCPU c.cpu) := by
  intro i
  rw [← entrySaved c.cpu i]
  apply read64_eq_of_cells
  intro j
  let p := savedBase c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val
  have dest : Crypto.Ed25519.PublicKey.RISCV64.snapshotBase (saved c.cpu) 0 =
      (slice (stackRegion c.cpu) 64 128).base := by
    simp only [Crypto.Ed25519.PublicKey.RISCV64.snapshotBase, (saved_regs c.cpu).1, BitVec.add_zero]
    change c.cpu.reg 2#5 - 496#64 = c.cpu.reg 2#5 - 560#64 + 64#64
    bv_omega
  have separate : (slice (stackRegion c.cpu) 64 128).Disjoint (savedSlice c.cpu) :=
    disjointSlices c.stack.ram.noWrap (by decide : 64 + 128 ≤ 560) (by decide : 448 + 104 ≤ 560)
      (by decide) (by decide) (by decide)
  change (execute (Crypto.Ed25519.PublicKey.RISCV64.snapshotCode 10#5 0 16) (saved c.cpu)).mem.cells p = _
  rw [(Crypto.Ed25519.PublicKey.RISCV64.snapshot_effect (saved c.cpu) 10#5 (by decide) 0 16 (by decide)
    (snapshotDisjoint c)).memory]
  exact writeWords_outside _ _ _ 16 p (dest.symm ▸ caller_outside_delta
    (slice (stackRegion c.cpu) 64 128) (slice_valid c.stack.ram.noWrap (by decide : 64 + 128 ≤ 560) (by decide))
    p (fun inside => separate p ⟨inside, savedInside c i j⟩))

private theorem capturedPlatform (s : CPU) (r : Reg) (held : r = 3#5 ∨ r = 4#5) :
    (capturedCPU s).reg r = s.reg r := by
  change (execute (Crypto.Ed25519.PublicKey.RISCV64.snapshotCode 10#5 0 16) (execute saveCode s)).reg r = _
  rw [← execute_append]
  apply Crypto.Ed25519.FePow.RISCV64.execute_keeps_register
  rcases held with rfl | rfl <;> decide +kernel

theorem captureBoundary {base : Addr} (c : Invocation base) : AtIndex c 0 (capturedCPU c.cpu) := by
  obtain ⟨_, capture⟩ := captured_path c
  have r := snapshot_regs c
  exact ⟨r.2.2, r.1, r.2.1, c.text.native capture, fun op => (c.child op).native capture,
    capture.keepsRead, capture.permissions, capturedSaved c, capturedPlatform c.cpu⟩

theorem ChildTrace.saves {base : Addr} {c : Invocation base} {s out : CPU} {i : Cursor}
    (trace : ChildTrace c s out i) (h : StageBoundary c s i) (saved : SavedSlots c.cpu s) :
    SavedSlots c.cpu out := by
  intro w
  rw [← saved w]
  apply read64_eq_of_cells
  intro j
  let p := savedBase c.cpu + BitVec.ofNat 64 (8 * w.val) + BitVec.ofNat 64 j.val
  have inside : (savedSlice c.cpu).Contains p := savedInside c w j
  apply trace.outside p
  · intro dst
    rcases shape : (stage i).dst with off | off
    · have valid : (Slot.local off).Valid := shape ▸ (stage_slots i).2.2.1
      have fit : off + 32 ≤ 384 := valid.2
      rw [shape, h.localAddress] at dst
      exact disjointSlices c.stack.ram.noWrap (by omega : 64 + off + 32 ≤ 560)
        (by decide : 448 + 104 ≤ 560) (by decide) (by decide) (by omega) p ⟨dst, inside⟩
    · have pStack := slice_inside c.stack.ram.noWrap (by decide : 448 + 104 ≤ 560) (by decide) p inside
      have valid : (Slot.output off).Valid := shape ▸ (stage_slots i).2.2.1
      rw [shape] at dst
      change (fieldRegion (s.reg 8#5 + BitVec.ofNat 64 off)).Contains p at dst
      rw [h.out] at dst
      exact c.stackOutput p ⟨pStack, slice_inside c.outputRAM.noWrap valid.2 (by decide) p dst⟩
  · intro scratch
    rw [h.scratchAddress] at scratch
    have starts : slice (stackRegion c.cpu) 0 64 = (⟨(stackRegion c.cpu).base, 64⟩ : Region) := by
      simp [slice]
    exact disjointSlices c.stack.ram.noWrap (by decide : 0 + 64 ≤ 560)
      (by decide : 448 + 104 ≤ 560) (by decide) (by decide) (by decide) p ⟨starts ▸ scratch, inside⟩

theorem nextStage {base : Addr} {c : Invocation base} {s : CPU} (i : Cursor) (entry : AtIndex c i.val s) :
    ∃ out, ∃ trace : ChildTrace c s out i, AtIndex c (i.val + 1) out ∧
      ∃ events, BorrowedSailTrace (borrow base c.cpu).protected s events out ∧
        events.length ≤ 4 + (match (stage i).operation with | .multiply => 236 | .add => 54 | .sub => 55) ∧
        events = observePolyCode (callCode i) s ++ trace.events := by
  let h := entry.boundary
  have serial : ∃ out, Nonempty (ChildTrace c s out i) := by
    cases hop : (stage i).operation
    · exact serialMul h hop
    · exact serialAdd h hop
    · exact serialSub h hop
  obtain ⟨out, ⟨trace⟩⟩ := serial
  have dispatch := call_path i c h.text h.pc (by have := c.aligned; omega) h.permissions
  have whole := dispatch.append trace.path
  have count : (Crypto.Ed25519.PublicKey.RISCV64.observePolyCode (callCode i) s).length = 4 := by
    rw [observePolyCode_length]
    fin_cases i <;> decide +kernel
  refine ⟨out, trace, ⟨?_, trace.stack.trans entry.stack, trace.resultBase.trans entry.out,
    entry.text.native whole, fun op => (entry.child op).native whole,
    fun p w grant => whole.keepsRead p w (entry.read p w grant),
    fun p => (whole.permissions p).trans (entry.perms p), trace.saves h entry.saved, ?_⟩,
    _, whole, ?_, rfl⟩
  · rw [trace.pc, stage_end]
  · intro r keep
    refine (trace.platform r keep).trans ((?_ : (called i s).reg r = s.reg r).trans (entry.platform r keep))
    unfold called
    apply Crypto.Ed25519.FePow.RISCV64.execute_keeps_register
    rcases keep with rfl | rfl <;> fin_cases i <;> decide +kernel
  · rw [List.length_append, count]
    exact Nat.add_le_add_left trace.bound 4

end Crypto.Ed25519.PointDouble.RISCV64
