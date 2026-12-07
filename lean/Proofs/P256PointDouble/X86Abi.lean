import Proofs.P256PointDouble.X86Borrowed

namespace Crypto.P256.PointDouble.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.HMACSHA256.X86_64 (savedBase restoredState restored_stack_and_link restored_register
  frame_saved_outside frame_saved_memory frame_saved_word)
open Crypto.P256.ModMul.X86_64 (scratchRegion linkRegion pushed_byte)
open Crypto.P256.PointLoad.X86_64 (FieldEffect fieldMemory fieldRead)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 savedReg)
open Crypto.P256.ModAdd (Words)

set_option maxRecDepth 17000
set_option maxHeartbeats 9000000

def callScratch (s : Cpu) : Region := ⟨s.regs.get .rsp - 56#64, 48⟩
def callLink (s : Cpu) : Region := ⟨s.regs.get .rsp - 8#64, 8⟩
def savedRegion (s : Cpu) : Region := ⟨savedBase s, 56⟩
def inputRegion (s : Cpu) : Region := ⟨s.regs.get .rsi, 96⟩

theorem loaded_coordinates (s : Cpu) (live : s.ms = none)
    (copy : Copied copyIn (openFrame s) (loadPoint s) 12)
    (inputValid : (inputRegion s).Valid) (saveValid : (savedRegion s).Valid)
    (apart : (savedRegion s).Disjoint (inputRegion s)) :
    (⟨values (loadPoint s) 0, values (loadPoint s) 1, values (loadPoint s) 2⟩ : Point Nat) =
      pointAt s (s.regs.get .rsi) := by
  have origin : (source copyIn (openFrame s)).base = s.regs.get .rsi := by
    change (openFrame s).regs.get .rsi + 0#64 = _
    simpa only [BitVec.add_zero] using (open_frame_effect s live).input
  have stable (p : Val) (inside : (inputRegion s).Contains p) :
      (byteView (openFrame s).mem).cells p = (byteView s.mem).cells p := by
    have far := caller_outside_delta _ saveValid p (fun hit => apart p ⟨hit, inside⟩)
    have outside := frame_saved_outside .finish s p (by change 56 ≤ (p - savedBase s).toNat at far; omega)
    rw [(open_frame_effect s live).memory, ← frame_saved_memory .finish s]
    change (Arm64.Memory.ofFn (Crypto.HMACSHA256.X86_64.enteredFrame .finish s).mem.read).cells p =
      (Arm64.Memory.ofFn s.mem.read).cells p
    simp [Arm64.Memory.ofFn, outside]
  have x := copied_limbs copyIn (openFrame s) (loadPoint s) copy 0
  have y := copied_limbs copyIn (openFrame s) (loadPoint s) copy 1
  have z := copied_limbs copyIn (openFrame s) (loadPoint s) copy 2
  rw [origin] at x y z
  have same (off : Nat) (fit : off + 32 ≤ 96) :=
    Crypto.P256.PointLoad.read_limbs_on inputValid stable off fit
  have x' : readLimbs (byteView (loadPoint s).mem) (argumentAddress (loadPoint s) 0) =
      readLimbs (byteView s.mem) (s.regs.get .rsi) := by
    have matching := x.trans (same 0 (by decide))
    simpa [destination, copyIn, argumentAddress] using matching
  have y' : readLimbs (byteView (loadPoint s).mem) (argumentAddress (loadPoint s) 1) =
      readLimbs (byteView s.mem) (s.regs.get .rsi + 32#64) := by
    have matching := y.trans (same 32 (by decide))
    simpa [destination, copyIn, argumentAddress] using matching
  have z' : readLimbs (byteView (loadPoint s).mem) (argumentAddress (loadPoint s) 2) =
      readLimbs (byteView s.mem) (s.regs.get .rsi + 64#64) := by
    have matching := z.trans (same 64 (by decide))
    simpa [destination, copyIn, argumentAddress] using matching
  unfold pointAt values
  rw [x', y', z']

private theorem outside_step {base : Val} {i : CallIndex} {s : Cpu} {words : Words}
    (entry : Entered base i s (entered i s)) (work : SlotGeometry s) (scratch : ChildStack i s)
    (effect : FieldEffect (operation i).kind (entered i s) (performed i s) words)
    (p : Val) (outside : ∀ j : Slot, j.val ≠ 10 → ¬(slotRegion s j).Contains p)
    (awayScratch : ¬(callScratch s).Contains p) (awayLink : ¬(callLink s).Contains p) :
    (byteView (performed i s).mem).cells p = (byteView s.mem).cells p := by
  let a := entered i s
  have writable : ∀ j : CallIndex, (operation j).dst.val ≠ 10 := by decide +kernel
  have far := caller_outside_delta _ (work.valid _) p (outside _ (writable i))
  have first : (byteView (performed i s).mem).cells p = (fieldMemory (operation i).kind a).cells p := by
    rw [effect.memory, entry.output]
    exact writeWords_outside _ _ _ 4 p far
  have link : linkRegion a = callLink s := by
    unfold linkRegion callLink
    rw [entry.stack]
  have callOutside : (byteView a.mem).cells p = (byteView s.mem).cells p := by
    have far := caller_outside_delta _ scratch.returnValid p (link.symm ▸ awayLink)
    rw [entry.memory, byteView_write64]
    rw [link] at far
    exact write64_cells_outside _ _ _ _ far
  have fieldOutside : (fieldMemory (operation i).kind a).cells p = (byteView a.mem).cells p := by
    cases kind : (operation i).kind with
    | add =>
      unfold fieldMemory
      rw [entry.output]
      exact writeWords_outside _ _ _ 4 p far
    | sub =>
      unfold fieldMemory
      rw [entry.output]
      exact writeWords_outside _ _ _ 4 p far
    | mul =>
      have shape : scratchRegion a = callScratch s := by
        unfold scratchRegion savedBase callScratch
        rw [entry.stack, BitVec.sub_sub]
        rfl
      have far := caller_outside_delta _ (scratch.savedValid kind) p (shape.symm ▸ awayScratch)
      change (byteView (Crypto.HMACSHA256.X86_64.pushedMemory a 6)).cells p = _
      simp [byteView, Arm64.Memory.ofFn, pushed_byte a p far]
  exact first.trans (fieldOutside.trans callOutside)

theorem CallSequence.keeps_outside {base : Val} {a : Authority} {indices : List CallIndex} {s t : Cpu}
    (path : CallSequence base a indices s t) (p : Val)
    (outside : ∀ j : Slot, j.val ≠ 10 → ¬(slotRegion s j).Contains p)
    (awayScratch : ¬(callScratch s).Contains p) (awayLink : ¬(callLink s).Contains p) :
    (byteView t.mem).cells p = (byteView s.mem).cells p := by
  induction path with
  | nil => rfl
  | @cons i tail s t _ words entry _ work geometry _ _ _ _ effect _ ih =>
    have stable := outside_step entry work geometry effect p outside awayScratch awayLink
    have stack : (performed i s).regs.get .rsp = s.regs.get .rsp := by
      rw [effect.stack, entry.stack]
      bv_omega
    have address (j : Slot) (localSlot : j.val ≠ 10) :
        slotRegion (performed i s) j = slotRegion s j := by
      simp only [slotRegion, argumentAddress, if_neg localSlot, stack]
    have scratch : callScratch (performed i s) = callScratch s := by simp only [callScratch, stack]
    have link : callLink (performed i s) = callLink s := by simp only [callLink, stack]
    exact (ih (fun j localSlot => (address j localSlot).symm ▸ outside j localSlot)
      (scratch.symm ▸ awayScratch) (link.symm ▸ awayLink)).trans stable

theorem saved_words {base : Val} {a : Authority} {s t : Cpu}
    (path : CallSequence base a (List.finRange 34) (loadPoint s) t)
    (saveValid : (savedRegion s).Valid)
    (input : Copied copyIn (openFrame s) (loadPoint s) 12)
    (output : Copied copyOut t (storePoint t) 12)
    (inputValid : (destination copyIn (openFrame s)).Valid)
    (outputValid : (destination copyOut t).Valid)
    (inputApart : (destination copyIn (openFrame s)).Disjoint (savedRegion s))
    (outputApart : (destination copyOut t).Disjoint (savedRegion s))
    (slotsApart : ∀ j : Slot, j.val ≠ 10 → (slotRegion (loadPoint s) j).Disjoint (savedRegion s))
    (scratchApart : (callScratch (loadPoint s)).Disjoint (savedRegion s))
    (linkApart : (callLink (loadPoint s)).Disjoint (savedRegion s)) :
    ∀ off, off + 8 ≤ 56 →
      (storePoint t).mem.readSize .q (savedBase s + BitVec.ofNat 64 off) =
        (openFrame s).mem.readSize .q (savedBase s + BitVec.ofNat 64 off) := by
  have frozen (p : Val) (inside : (savedRegion s).Contains p) :
      (byteView (storePoint t).mem).cells p = (byteView (openFrame s).mem).cells p := by
    have first : (byteView (loadPoint s).mem).cells p = (byteView (openFrame s).mem).cells p := by
      rw [input.memory]
      exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ inputValid p
        (fun hit => inputApart p ⟨hit, inside⟩))
    have during := path.keeps_outside p (fun j localSlot hit => slotsApart j localSlot p ⟨hit, inside⟩)
      (fun hit => scratchApart p ⟨hit, inside⟩) (fun hit => linkApart p ⟨hit, inside⟩)
    have last : (byteView (storePoint t).mem).cells p = (byteView t.mem).cells p := by
      rw [output.memory]
      exact writeWords_outside _ _ _ 12 _ (caller_outside_delta _ outputValid p
        (fun hit => outputApart p ⟨hit, inside⟩))
    exact last.trans (during.trans first)
  intro off fit
  rw [byteView_read64, byteView_read64]
  exact Crypto.P256.PointLoad.read_word_on saveValid frozen off fit

theorem caller_link {s : Cpu} (live : s.ms = none) :
    (openFrame s).mem.readSize .q (savedBase s + BitVec.ofNat 64 48) = s.mem.readSize .q (s.regs.get .rsp) := by
  rw [(open_frame_effect s live).memory, ← frame_saved_memory .finish s]
  have place : savedBase s + BitVec.ofNat 64 48 = s.regs.get .rsp := by unfold savedBase; bv_omega
  rw [place, byteView_read64, byteView_read64]
  apply Crypto.HMACSHA256.ARM64.read64_eq_of_cells
  intro i
  have away : 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 i.val - savedBase s).toNat := by
    rw [show s.regs.get .rsp + BitVec.ofNat 64 i.val - savedBase s = BitVec.ofNat 64 (48 + i.val) by
      unfold savedBase
      rw [BitVec.ofNat_add]
      change s.regs.get .rsp + BitVec.ofNat 64 i.val - (s.regs.get .rsp - 48#64) = 48#64 + BitVec.ofNat 64 i.val
      bv_omega, BitVec.toNat_ofNat]
    omega
  have kept := frame_saved_outside .finish s _ away
  change (Arm64.Memory.ofFn (Crypto.HMACSHA256.X86_64.enteredFrame .finish s).mem.read).cells _ =
    (Arm64.Memory.ofFn s.mem.read).cells _
  simp [Arm64.Memory.ofFn, kept]

theorem restore_slots {base : Val} {a : Authority} {s t : Cpu}
    (live : s.ms = none) (path : CallSequence base a (List.finRange 34) (loadPoint s) t)
    (saveValid : (savedRegion s).Valid)
    (input : Copied copyIn (openFrame s) (loadPoint s) 12)
    (output : Copied copyOut t (storePoint t) 12)
    (inputValid : (destination copyIn (openFrame s)).Valid)
    (outputValid : (destination copyOut t).Valid)
    (inputApart : (destination copyIn (openFrame s)).Disjoint (savedRegion s))
    (outputApart : (destination copyOut t).Disjoint (savedRegion s))
    (slotsApart : ∀ j : Slot, j.val ≠ 10 → (slotRegion (loadPoint s) j).Disjoint (savedRegion s))
    (scratchApart : (callScratch (loadPoint s)).Disjoint (savedRegion s))
    (linkApart : (callLink (loadPoint s)).Disjoint (savedRegion s))
    (finish : closeFrame (storePoint t) = restoredState (storePoint t) 328#64 7) :
    (∀ i : Fin 6, (closeFrame (storePoint t)).regs.get (savedReg i) = s.regs.get (savedReg i)) ∧
      (closeFrame (storePoint t)).rip = s.mem.readSize .q (s.regs.get .rsp) := by
  have word := saved_words path saveValid input output inputValid outputValid inputApart outputApart slotsApart
    scratchApart linkApart
  have stack : (storePoint t).regs.get .rsp = s.regs.get .rsp - 376#64 :=
    (output.registers .rsp (by decide)).trans
      ((call_registers path).1.trans ((input.registers .rsp (by decide)).trans (open_frame_effect s live).stack))
  constructor
  · intro i
    rw [finish, restored_register, stack]
    have addr : s.regs.get .rsp - 376#64 + 328#64 = savedBase s := by unfold savedBase; bv_omega
    rw [addr, word _ (by omega), (open_frame_effect s live).memory, ← frame_saved_memory .finish s]
    exact frame_saved_word .finish s i
  · rw [finish, (restored_stack_and_link (storePoint t) 328#64 7).2.1, stack]
    have addr : s.regs.get .rsp - 376#64 + 328#64 + 48#64 = savedBase s + BitVec.ofNat 64 48 := by
      unfold savedBase
      bv_omega
    rw [addr, word 48 (by decide)]
    exact caller_link live

end Crypto.P256.PointDouble.X86_64
