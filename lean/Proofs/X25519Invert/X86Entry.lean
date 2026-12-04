import Proofs.X25519Invert.X86Regions

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append callerStack callerEnter enteredCaller
  entered_caller_state caller_enter_execution move move_effect readWord writeWord word_read_permitted word_write_permitted execute_append)
open Crypto.ChaCha20.X86_64 (execute)

def entryState (s : Cpu) := enteredCaller s 72#64 4
def entryHead (s : Cpu) := execute entryBody (entryState s)

theorem EntryRegions.stack_outside {a : Authority} {s : Cpu} (r : EntryRegions a s)
    (offset size : Nat) (fits : offset + size ≤ 200) (p : Val) (outside : ¬(fullStack s).Contains p) :
    size ≤ (p - (regionSlice (fullStack s) offset size).base).toNat := by
  exact caller_outside_delta _ (regionSlice_valid _ _ _ r.stack_valid fits) _ (fun here =>
    outside (regionSlice_inside _ _ _ r.stack_valid fits _ here))

theorem entry_separation {a : Authority} {s : Cpu} (r : EntryRegions a s) :
    ∀ i < 4, ∀ j : Fin 8, 32 ≤
      (((entryState s).regs.get .rsi + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 j.val) -
        (entryState s).regs.get .rsp).toNat := by
  obtain ⟨_, _, regs, _⟩ := entered_caller_state s 72#64 4
  have regsEq : (entryState s).regs = _ := regs
  intro i hi j
  rw [regsEq, Regs.get_set_same, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), stack_coordinates]
  apply r.stack_outside 80 32 (by decide)
  intro inside
  apply r.inputApart _ ⟨inside, ?_⟩
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ r.inputValid _ (by change _ < 32; have := j.isLt; omega)

theorem init_grants {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none) :
    DataGrants a entryBody (entryState s) := by
  let before := entryState s
  let ready := step (move .rbx .rdi) before
  let copied := execute initializePrefix ready
  obtain ⟨beforeLive, _, beforeRegs, _⟩ := entered_caller_state s 72#64 4
  have live0 : before.ms = none := beforeLive.trans live
  have beforeShape : before.regs = s.regs.set .rsp (callerStack s 72#64) := beforeRegs
  have effect := move_effect before .rbx .rdi live0
  have live1 : ready.ms = none := (congrArg Cpu.ms effect).trans live0
  have sp1 : ready.regs.get .rsp = (fullStack s).base + 80#64 := by
    rw [show ready = _ from effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsp),
      beforeShape, Regs.get_set_same, stack_coordinates]
  have src : ready.regs.get .rsi = s.regs.get .rsi := by
    rw [show ready = _ from effect, Regs.get_set_ne _ _ _ _ (by decide : GPR.rbx ≠ .rsi),
      beforeShape, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi)]
  have normalSP : ready.regs.get .rsp = before.regs.get .rsp := by rw [beforeShape, Regs.get_set_same, stack_coordinates, sp1]
  have normalSrc : ready.regs.get .rsi = before.regs.get .rsi := by
    rw [beforeShape, Regs.get_set_ne _ _ _ _ (by decide : GPR.rsp ≠ .rsi), src]
  have input (i : Nat) (hi : i < 4) : DataPermitted a (readWord (ready.regs.get .rsi + BitVec.ofNat 64 (0 + 8 * i))) := by
    rw [src, Nat.zero_add]
    apply word_read_permitted
    intro j hj
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact r.inputRead _ (caller_region_contains_offset _ r.inputValid _ (by change _ < 32; omega))
  have stack (i : Nat) (hi : i < 8) : DataPermitted a (writeWord (ready.regs.get .rsp + BitVec.ofNat 64 (8 * i))) := by
    rw [sp1, BitVec.add_assoc, ← show BitVec.ofNat 64 80 = 80#64 from rfl, ← BitVec.ofNat_add]
    exact r.stack_write_word _ (by omega)
  have shape := copy_prefix ready .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5)
    4 live1 (by decide) (by decide) (by
      intro i hi j
      rw [normalSP, normalSrc, Nat.zero_add, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      exact entry_separation r i hi j)
  have copy := copy_grants a ready .rsi .rsp 0 0 (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5)
    4 live1 (by decide) (by decide) input (fun i hi => by rw [Nat.zero_add]; exact stack i (by omega))
  have copyStack : copied.regs.get .rsp = ready.regs.get .rsp := shape.regs .rsp (by decide)
  have acc := accumulator_grants a copied shape.live (fun i => by
    rw [copyStack, BitVec.add_assoc, ← show BitVec.ofNat 64 32 = 32#64 from rfl, ← BitVec.ofNat_add,
      show 32 + 8 * i.val = 8 * (4 + i.val) by omega]
    exact stack (4 + i.val) (by have := i.isLt; omega))
  rw [init_split, List.append_assoc, data_grants_append, data_grants_append]
  exact ⟨⟨⟨[], rfl, by simp⟩, trivial⟩, copy, acc⟩

theorem entry_fragments : checkFragment 0 (callerEnter 72#64 4) = true ∧ checkFragment 14 entryBody = true ∧
    checkFragment 0xa5 finishBody = true ∧ checkFragment 0xc8 (Crypto.HMACSHA256.X86_64.returnCode 72#64 4) = true := by
  decide +kernel

end Crypto.X25519.Invert.X86_64
