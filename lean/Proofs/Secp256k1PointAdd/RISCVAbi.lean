import Proofs.Secp256k1PointAdd.RISCVLinkedSail

namespace Crypto.Secp256k1.PointAdd.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (savedBase caller_return_slot frameSlotAddress savedOffset)
open Crypto.HMACSHA256.RISCV64 (FrameSlot frameSlots frameSlot)
open Crypto.HMACSHA256.ARM64 (writeWords_outside read64_eq_of_cells writeWords_word)
open Crypto.P256.PointLoad.RISCV64 (fieldMemory)

set_option maxRecDepth 18000
set_option maxHeartbeats 8500000

def savedRegion (s : CPU) : Region := ⟨savedBase s, 104⟩

private theorem outside_step {base : Addr} {s : CPU} {i : CallIndex} {words}
    (entry : Entered base i s (entered i s)) (geometry : SlotGeometry s)
    (stack : (operation i).kind = .mul → ChildStack i s)
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words)
    (p : Addr) (outside : ∀ j : Slot, j.val ≠ 14 → ¬(slotRegion s j).Contains p)
    (outsideScratch : ¬(scratch s).Contains p) :
    (performed i s).mem.cells p = s.mem.cells p := by
  let a := entered i s
  have distance := caller_outside_delta _ (geometry.valid (operation i).dst) p
    (outside _ (destination_local i))
  have first : (performed i s).mem.cells p = (fieldMemory (operation i).kind a).cells p := by
    rw [effect.memory, entry.output]
    exact writeWords_outside _ _ _ 4 p distance
  have saved : (fieldMemory (operation i).kind a).cells p = s.mem.cells p := by
    cases kind : (operation i).kind with
    | add => exact congrArg (fun m => m.cells p) entry.memory
    | sub => exact congrArg (fun m => m.cells p) entry.memory
    | mul =>
      have shape : Crypto.P256.ModMul.RISCV64.stackRegion a = scratch s := by
        simp [Crypto.P256.ModMul.RISCV64.stackRegion, Crypto.P256.ModMul.RISCV64.savedStack, scratch]
        exact entry.stack
      have separate : ¬(Crypto.P256.ModMul.RISCV64.stackRegion a).Contains p := shape.symm ▸ outsideScratch
      exact (Crypto.P256.ModMul.RISCV64.save_outside a (stack kind).valid p separate).trans
        (congrArg (fun m => m.cells p) entry.memory)
  exact first.trans saved

theorem CallSequence.keeps_outside {base : Addr} {indices : List CallIndex} {s t : CPU}
    (path : CallSequence base indices s t)
    (p : Addr) (outside : ∀ j : Slot, j.val ≠ 14 → ¬(slotRegion s j).Contains p)
    (outsideScratch : ¬(scratch s).Contains p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @cons i tail s t _ _ words entry geometry stack _ _ _ effect _ _ ih =>
    have stackEq : (performed i s).reg 2 = s.reg 2 := effect.stack.trans entry.stack
    have stable := outside_step entry geometry stack effect p outside outsideScratch
    have after : ∀ j : Slot, j.val ≠ 14 → ¬(slotRegion (performed i s) j).Contains p := by
      intro j localSlot
      have addr : argumentAddress (performed i s) j = argumentAddress s j := by
        unfold argumentAddress
        rw [if_neg localSlot, if_neg localSlot]
        rw [stackEq]
      simpa only [slotRegion, addr] using outside j localSlot
    have scratchEq : scratch (performed i s) = scratch s := by
      unfold scratch
      have h : (performed i s).reg 2 = s.reg 2 := stackEq
      rw [h]
    exact (ih after (scratchEq.symm ▸ outsideScratch)).trans stable

theorem opened_input_unchanged (s : CPU) (r : Region) (available : r.Valid)
    (frame : (savedRegion s).Valid) (apart : (savedRegion s).Disjoint r)
    (offset : Nat) (fit : offset + 32 ≤ r.bytes) :
    Crypto.P256.ModAdd.RISCV64.readLimbs (openFrame s).mem (r.base + BitVec.ofNat 64 offset) =
      Crypto.P256.ModAdd.RISCV64.readLimbs s.mem (r.base + BitVec.ofNat 64 offset) := by
  apply Crypto.P256.PointLoad.read_limbs_on available _ offset fit
  intro p inside
  have far := caller_outside_delta _ frame p (fun hit => apart p ⟨hit, inside⟩)
  rw [(open_frame_effect s).memory]
  exact writeWords_outside _ _ _ 13 _ far

theorem slots_restored {base : Addr} {s t : CPU}
    (path : CallSequence base (List.finRange 33) (loadPoint s) t)
    (saveValid : (savedRegion s).Valid)
    (input : InputsCopied s)
    (output : Copied copyOut t (storePoint t) 12)
    (geometry : InputGeometry s)
    (outputValid : (destination copyOut t).Valid)
    (inputApart : (destination copyIn (openFrame s)).Disjoint (savedRegion s))
    (secondApart : (destination copySecond (openFrame s)).Disjoint (savedRegion s))
    (outputApart : (destination copyOut t).Disjoint (savedRegion s))
    (slotsApart : ∀ j : Slot, j.val ≠ 14 → (slotRegion (loadPoint s) j).Disjoint (savedRegion s))
    (scratchApart : (scratch (loadPoint s)).Disjoint (savedRegion s)) :
    (∀ i : Fin 13, (closeFrame (storePoint t)).reg (frameSlot i.val).register =
      s.reg (frameSlot i.val).register) ∧
      (closeFrame (storePoint t)).pc = s.reg 1#5 &&& ~~~(1#64) := by
  have kept (p : Addr) (inside : (savedRegion s).Contains p) :
      (storePoint t).mem.cells p = (openFrame s).mem.cells p := by
    have first : (loadPoint s).mem.cells p = (openFrame s).mem.cells p := by
      exact input.outside geometry (fun h => inputApart p ⟨h, inside⟩)
        (fun h => secondApart p ⟨h, inside⟩)
    have second := path.keeps_outside p (fun j h hit => slotsApart j h p ⟨hit, inside⟩)
      (fun hit => scratchApart p ⟨hit, inside⟩)
    have third : (storePoint t).mem.cells p = t.mem.cells p := by
      rw [output.memory]
      exact writeWords_outside _ _ _ 12 p (caller_outside_delta _ outputValid p
        (fun h => outputApart p ⟨h, inside⟩))
    exact third.trans (second.trans first)
  have stack : (storePoint t).reg 2#5 = s.reg 2#5 - 560#64 :=
    (output.registers 2 (by decide)).trans
      ((call_registers path).1.trans ((input.registers 2 (by decide)).trans (open_frame_effect s).stack))
  have word (i : Fin 13) :
      (storePoint t).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
    have recovered := Crypto.P256.PointLoad.read_word_on saveValid kept (8 * i.val)
      (by change 8 * i.val + 8 ≤ 104; omega)
    have init : (openFrame s).mem.read64 (savedBase s + BitVec.ofNat 64 (8 * i.val)) =
        s.reg (frameSlot i.val).register := by
      rw [(open_frame_effect s).memory]
      exact writeWords_word _ _ _ 13 i.val i.isLt (by decide)
    exact recovered.trans init
  constructor
  · intro i
    have geometry : ∀ j : Fin 13, frameSlot j.val ∈ frameSlots ∧ (frameSlot j.val).index = j.val :=
      by decide +kernel
    have restored := caller_return_slot 448 (storePoint t) (frameSlot i.val) (geometry i).1
    change (closeFrame (storePoint t)).reg (frameSlot i.val).register = _
    have offset : frameSlotAddress 448 (storePoint t) (frameSlot i.val) =
        savedBase s + BitVec.ofNat 64 (8 * i.val) := by
      unfold frameSlotAddress savedOffset savedBase
      rw [stack, (geometry i).2, BitVec.ofNat_add]
      change s.reg 2#5 - 560#64 + (448#64 + _) = s.reg 2#5 - 112#64 + _
      bv_omega
    rw [closeFrame, leave_code_effect]
    exact restored.trans ((congrArg ((storePoint t).mem.read64) offset).trans (word i))
  · have ret := (close_frame_effect (storePoint t)).2.1
    have addr : (storePoint t).reg 2#5 + 448#64 = savedBase s + BitVec.ofNat 64 (8 * (0 : Fin 13).val) := by
      rw [stack, savedBase]
      change s.reg 2#5 - 560#64 + 448#64 = s.reg 2#5 - 112#64 + 0#64
      bv_omega
    rw [ret, addr, word 0]
    rfl

end Crypto.Secp256k1.PointAdd.RISCV64
