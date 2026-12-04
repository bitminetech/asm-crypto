import Proofs.AES128GHASH.X86.BodyPaths
import Proofs.AES128GHASH.X86.Serial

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

private def pushCode (items : List (GPR × Nat)) : List Instr :=
  items.map (fun (r, n) => ⟨.push .q (.reg r), n⟩)

private def pushTrace : List (GPR × Nat) → Val → List DataAccess
  | [], _ => []
  | _ :: rest, sp => ⟨true, sp - 8#64, 8⟩ :: pushTrace rest (sp - 8#64)

private theorem push_trace (items : List (GPR × Nat)) (s : Cpu) (live : s.ms = none) :
    dataTrace (pushCode items) s = pushTrace items (s.regs.get .rsp) := by
  induction items generalizing s with
  | nil => rfl
  | cons item rest ih =>
    have one : X86.step ⟨.push .q (.reg item.1), item.2⟩ s = saveRegister s item := by
      rw [step_push_reg _ _ live]
      simp [saveRegister, Cpu.getReg, Value.trunc_q, Size.bytes]
    have active : (saveRegister s item).ms = none := live
    change [⟨true, s.regs.get .rsp - 8#64, 8⟩] ++
      dataTrace (pushCode rest) (X86.step ⟨.push .q (.reg item.1), item.2⟩ s) = _
    rw [one, ih _ active]
    simp only [pushTrace, saveRegister, Regs.get_set_same, List.cons_append, List.nil_append]

theorem frame_enter_trace (s : Cpu) (live : s.ms = none) :
    dataTrace frameEnter s =
      [⟨true, s.regs.get .rsp - 8#64, 8⟩, ⟨true, s.regs.get .rsp - 16#64, 8⟩,
       ⟨true, s.regs.get .rsp - 24#64, 8⟩, ⟨true, s.regs.get .rsp - 32#64, 8⟩,
       ⟨true, s.regs.get .rsp - 40#64, 8⟩, ⟨true, s.regs.get .rsp - 48#64, 8⟩] := by
  change dataTrace (pushCode saveSlots ++ [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩]) s = _
  rw [data_trace_append, push_trace _ _ live]
  have no r : dataTrace [⟨.bin .sub .q (.reg .rsp) (.imm 24), 4⟩] r = [] := rfl
  simp only [no, List.append_nil, saveSlots, pushTrace, BitVec.sub_sub]
  rfl


end AES128GHASH.X86_64
