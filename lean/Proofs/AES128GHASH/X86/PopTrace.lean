import Proofs.AES128GHASH.X86.PopHelpers

namespace AES128GHASH.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.X86_64 (Event)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (CodeAuthority loadWord load_word_effect move)
open Crypto.HMACSHA256 (stackRegion_valid)
open Crypto.HMACSHA256.X86_64 (saveSlots saveRegister popInstruction returnSlots restoreSlot
  releaseFrame release_step pop_step)

private theorem fixed_slots : ∀ x ∈ returnSlots, x.1 ≠ .rsp := by
  intro x present
  simp only [returnSlots, List.mem_cons, List.not_mem_nil, or_false] at present
  rcases present with h | h | h | h | h | h <;> subst x <;> decide

private theorem pop_stack_offsets (sp : Val) : popTrace returnSlots (sp + 24#64) =
      [⟨false, sp + 24#64, 8⟩, ⟨false, sp + 32#64, 8⟩,
       ⟨false, sp + 40#64, 8⟩, ⟨false, sp + 48#64, 8⟩,
       ⟨false, sp + 56#64, 8⟩, ⟨false, sp + 64#64, 8⟩,
       ⟨false, sp + 72#64, 8⟩] := by
  simp only [popTrace, returnSlots, BitVec.add_assoc, BitVec.reduceAdd]

private theorem frame_return_shape : frameReturn =
    [⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩] ++
      (returnSlots.map popInstruction ++ [⟨.ret, 1⟩]) := rfl

private theorem release_trace (s : Cpu) :
    dataTrace [⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩] s = [] := rfl

private theorem execute_release (s : Cpu) (live : s.ms = none) :
    execute [⟨.bin .add .q (.reg .rsp) (.imm 24#64), 4⟩] s = releaseFrame s 24#64 4 :=
  release_step s _ _ live

theorem frame_return_trace (s : Cpu) (live : s.ms = none) :
    dataTrace frameReturn s =
      [⟨false, s.regs.get .rsp + 24#64, 8⟩, ⟨false, s.regs.get .rsp + 32#64, 8⟩,
       ⟨false, s.regs.get .rsp + 40#64, 8⟩, ⟨false, s.regs.get .rsp + 48#64, 8⟩,
       ⟨false, s.regs.get .rsp + 56#64, 8⟩, ⟨false, s.regs.get .rsp + 64#64, 8⟩,
       ⟨false, s.regs.get .rsp + 72#64, 8⟩] := by
  rw [frame_return_shape, data_trace_append, release_trace, List.nil_append, execute_release s live]
  have active : (releaseFrame s 24#64 4).ms = none := live
  rw [pop_trace returnSlots _ active fixed_slots]
  have sp : (releaseFrame s 24#64 4).regs.get .rsp = s.regs.get .rsp + 24#64 :=
    by simp only [releaseFrame, Regs.get_set_same]
  exact (congrArg (popTrace returnSlots) sp).trans (pop_stack_offsets _)

end AES128GHASH.X86_64
