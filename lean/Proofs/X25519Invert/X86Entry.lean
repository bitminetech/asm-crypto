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

theorem init_grants {a : Authority} {s : Cpu} (r : EntryRegions a s) (live : s.ms = none) :
    DataGrants a entryBody (entryState s) := by
  let before := entryState s
  let ready := execute [move .rbx .rsi, move .r13 .rdi] before
  obtain ⟨beforeLive, _, beforeRegs, _⟩ := entered_caller_state s 72#64 4
  have live0 : before.ms = none := beforeLive.trans live
  obtain ⟨_, sp, status⟩ := init_moves before live0
  have address : ready.regs.get .rsp = (fullStack s).base + 80#64 := by
    rw [show ready.regs.get .rsp = before.regs.get .rsp from sp,
      show before.regs = _ from beforeRegs, Regs.get_set_same, stack_coordinates]
  rw [init_split, data_grants_append]
  refine ⟨⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩,
    accumulator_grants a ready status ?_⟩
  intro i
  rw [address, BitVec.add_assoc _ 80#64, show 80#64 + 32#64 = BitVec.ofNat 64 112 from rfl,
    BitVec.add_assoc, ← BitVec.ofNat_add]
  exact r.stack_write_word _ (by have := i.isLt; omega)

theorem entry_fragments : checkFragment 0 (callerEnter 72#64 4) = true ∧ checkFragment 14 entryBody = true ∧
    checkFragment 0xab finishBody = true ∧ checkFragment 0xce (Crypto.HMACSHA256.X86_64.returnCode 72#64 4) = true := by
  decide +kernel

end Crypto.X25519.Invert.X86_64
