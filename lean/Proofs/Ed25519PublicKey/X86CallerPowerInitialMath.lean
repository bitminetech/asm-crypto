import Proofs.Ed25519PublicKey.X86CallerPowerEntry
import Proofs.Ed25519PublicKey.X86CallerPowerInitWords
import Proofs.Ed25519PublicKey.X86CallerPointSnapshotReference

namespace Crypto.Ed25519.PublicKey.X86_64

open X86
open Crypto.Poly1305.X86_64 (callerStack enteredCaller caller_enter_execution entered_caller_state move_effect move)
open Crypto.HMACSHA256.X86_64 (savedBase frame_saved_memory frame_saved_outside)
open Crypto.X86_64 (byteView)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open EthLib.Base.ByteOrder (ofLE)

private theorem powerPointerRegs (s : Cpu) (live : s.ms = none) :
    (run powerPointers s).regs = (s.regs.set .rbx (s.regs.get .rdx)).set .r13 (s.regs.get .rsi) ∧
      (run powerPointers s).mem = s.mem := by
  let a := step (move .rbx .rdx) s
  have ae := move_effect s .rbx .rdx live
  have active : a.ms = none := (congrArg Cpu.ms ae).trans live
  have be := move_effect a .r13 .rsi active
  change (step (move .r13 .rsi) a).regs = _ ∧ (step (move .r13 .rsi) a).mem = _
  rw [be, show a = _ from ae, Regs.get_set_ne _ _ _ _ (by decide)]
  exact ⟨rfl, rfl⟩

structure PowerEntryValues (s : Cpu) : Prop where
  table : (powerEntered s).regs.get .r13 = s.regs.get .rsi
  target : (powerEntered s).regs.get .rbx = s.regs.get .rdx
  input : fieldAt (powerEntered s) ((powerEntered s).regs.get .rsp) = fieldAt s (s.regs.get .rdi)
  one : ofLE (powerAccumulator (powerEntered s)) = 1

private theorem powerSource_preserved (s : Cpu) (live : s.ms = none)
    (apart : ∀ j : Fin 32, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - savedBase s).toNat) :
    fieldAt (powerMoved s) (s.regs.get .rdi) = fieldAt s (s.regs.get .rdi) := by
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have status := entered_caller_state s 72#64 4
  have savedLive : (powerSaved s).ms = none := by rw [shape]; exact status.1.trans live
  have pointers := powerPointerRegs (powerSaved s) savedLive
  have memory : (powerMoved s).mem = (Crypto.HMACSHA256.X86_64.enteredFrame .entry s).mem := by
    rw [show (powerMoved s).mem = _ from pointers.2, shape, status.2.2.2, frame_saved_memory]
  apply fieldAt_agrees
  intro j
  apply congrArg (fun b : BitVec 8 => some (none, b))
  rw [memory]
  exact frame_saved_outside .entry s _ (apart j)

set_option maxRecDepth 8192 in
private theorem powerSnapshot_value (s : Cpu) (pointers : (powerMoved s).ms = none)
    (apart : SnapshotSourceDisjoint (powerMoved s) .rdi 0 4) :
    fieldAt (powerCopied s) ((powerMoved s).regs.get .rsp) =
      fieldAt (powerMoved s) ((powerMoved s).regs.get .rdi) := by
  let p := (powerMoved s).regs.get .rsp
  let q := (powerMoved s).regs.get .rdi
  have word (i : Fin 4) : (powerCopied s).mem.readSize .q (p + BitVec.ofNat 64 (8 * i.val)) =
      (powerMoved s).mem.readSize .q (q + BitVec.ofNat 64 (8 * i.val)) := by
    have result := snapshotWords_word (powerMoved s) .rdi 0 4 pointers (by decide) apart (by decide) i
    change (powerCopied s).mem.readSize .q (p + 0#64 + BitVec.ofNat 64 (8 * i.val)) = _
      at result
    rwa [BitVec.add_zero] at result
  have zero : (powerCopied s).mem.readSize .q p = (powerMoved s).mem.readSize .q q := by
    have h := word ⟨0, by decide⟩
    change (powerCopied s).mem.readSize .q (p + 0#64) = (powerMoved s).mem.readSize .q (q + 0#64) at h
    simpa only [BitVec.add_zero] using h
  exact fieldAt_fourWords _ _ _ _ zero (word ⟨1, by decide⟩) (word ⟨2, by decide⟩) (word ⟨3, by decide⟩)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 12000000 in
theorem callerPowerEntry_values (s : Cpu) (live : s.ms = none)
    (apart : ∀ j : Fin 32, 48 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - savedBase s).toNat)
    (inputGap : ∀ j : Fin 32, 32 ≤ (s.regs.get .rdi + BitVec.ofNat 64 j.val - callerStack s 72#64).toNat) :
    PowerEntryValues s := by
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have status := entered_caller_state s 72#64 4
  have savedLive : (powerSaved s).ms = none := by rw [shape]; exact status.1.trans live
  have savedRegs (r : GPR) (held : r ≠ .rsp) : (powerSaved s).regs.get r = s.regs.get r := by
    rw [shape, status.2.2.1, Regs.get_set_ne _ _ _ _ (Ne.symm held)]
  have savedStack : (powerSaved s).regs.get .rsp = callerStack s 72#64 := by
    rw [shape, status.2.2.1, Regs.get_set_same]
  have args := powerPointers_view (powerSaved s) savedLive
  have ptrLive : (powerMoved s).ms = none := args.2.2.2
  have ptrStack : (powerMoved s).regs.get .rsp = callerStack s 72#64 := args.2.1.trans savedStack
  have ptrSource : (powerMoved s).regs.get .rdi = s.regs.get .rdi := args.2.2.1.trans (savedRegs .rdi (by decide))
  have ptrRegs : (powerMoved s).regs = ((powerSaved s).regs.set .rbx ((powerSaved s).regs.get .rdx)).set
    .r13 ((powerSaved s).regs.get .rsi) := (powerPointerRegs (powerSaved s) savedLive).1
  have exponentPtr : (powerMoved s).regs.get .r13 = s.regs.get .rsi := by
    rw [ptrRegs, Regs.get_set_same, savedRegs .rsi (by decide)]
  have destPtr : (powerMoved s).regs.get .rbx = s.regs.get .rdx := by
    rw [ptrRegs, Regs.get_set_ne _ _ _ _ (by decide), Regs.get_set_same, savedRegs .rdx (by decide)]
  have copiedRegs (r : GPR) (held : r ≠ .rax) := snapshotWords_keepsRegister (powerMoved s) .rdi 0 ptrLive r held 4
  have copiedLive : (powerCopied s).ms = none := (copiedRegs .rsp (by decide)).2
  have copiedSP : (powerCopied s).regs.get .rsp = (powerMoved s).regs.get .rsp := (copiedRegs .rsp (by decide)).1
  have apartSnapshot : SnapshotSourceDisjoint (powerMoved s) .rdi 0 4 := by
    intro i j
    rw [ptrSource, ptrStack, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero,
      BitVec.add_assoc, ← BitVec.ofNat_add]
    have gap := inputGap ⟨8 * i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩
    exact le_trans (by have := i.isLt; omega) gap
  have value := powerSnapshot_value s ptrLive apartSnapshot
  have rest := powerInit_memory (powerCopied s) copiedLive
  have t : (powerEntered s).regs.get .r13 = s.regs.get .rsi := (powerEnteredCopied s).symm ▸
    (rest.2 .r13 (by decide)).trans ((copiedRegs .r13 (by decide)).1.trans exponentPtr)
  have d : (powerEntered s).regs.get .rbx = s.regs.get .rdx := (powerEnteredCopied s).symm ▸
    (rest.2 .rbx (by decide)).trans ((copiedRegs .rbx (by decide)).1.trans destPtr)
  have input : fieldAt (powerEntered s) ((powerEntered s).regs.get .rsp) = fieldAt s (s.regs.get .rdi) := by
    rw [powerEnteredCopied, rest.2 .rsp (by decide), powerInit_keepsInput _ copiedLive, copiedSP, value, ptrSource]
    exact powerSource_preserved s live apart
  exact ⟨t, d, input, (powerEnteredCopied s).symm ▸ powerInit_value (powerCopied s) copiedLive⟩

set_option maxRecDepth 8192 in
theorem callerPowerEntry_keepsSaved (s : Cpu) (live : s.ms = none) (i : Fin 56) :
    let p := savedBase s + BitVec.ofNat 64 i.val
    (byteView (powerEntered s).mem).cells p = (byteView (powerSaved s).mem).cells p := by
  let p := savedBase s + BitVec.ofNat 64 i.val
  let moved := powerMoved s
  let copied := powerCopied s
  have shape : powerSaved s = enteredCaller s 72#64 4 := caller_enter_execution s 72#64 4 live
  have status := entered_caller_state s 72#64 4
  have savedLive : (powerSaved s).ms = none := by rw [shape]; exact status.1.trans live
  have savedSP : (powerSaved s).regs.get .rsp = callerStack s 72#64 := by rw [shape, status.2.2.1, Regs.get_set_same]
  have args := powerPointers_view (powerSaved s) savedLive
  have movedLive : moved.ms = none := args.2.2.2
  have movedSP : moved.regs.get .rsp = callerStack s 72#64 := args.2.1.trans savedSP
  have copiedRun := snapshotWords_keepsRegister moved .rdi 0 movedLive .rsp (by decide) 4
  have copiedSP : copied.regs.get .rsp = callerStack s 72#64 := copiedRun.1.trans movedSP
  have copiedLive : copied.ms = none := copiedRun.2
  have atSaved : p = callerStack s 72#64 + BitVec.ofNat 64 (72 + i.val) := by
    dsimp only [p]
    rw [BitVec.ofNat_add, ← BitVec.add_assoc, callerStack, BitVec.sub_add_cancel]
    rfl
  have copiedCells : (byteView copied.mem).cells p = (byteView moved.mem).cells p := by
    apply snapshotWords_frame moved .rdi 0 4 movedLive p
    intro j fit
    rw [movedSP, atSaved]
    exact slotGap _ (72 + i.val) (0 + 8 * j) (by have := i.isLt; omega) (by omega) 8 (by decide) (Or.inr (by omega))
  have init := powerInit_memory copied copiedLive
  have cells : (byteView (powerEntered s).mem).cells p = (byteView copied.mem).cells p := by
    rw [powerEnteredCopied, init.1, copiedSP, atSaved]
    exact writeWords_outside _ _ _ 4 _ (slotGap _ (72 + i.val) 32 (by have := i.isLt; omega)
      (by decide) 32 (by decide) (Or.inr (by omega)))
  exact cells.trans (copiedCells.trans (congrArg (fun mem => (byteView mem).cells p)
    (powerPointerRegs (powerSaved s) savedLive).2))

end Crypto.Ed25519.PublicKey.X86_64
