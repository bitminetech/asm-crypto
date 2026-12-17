import Proofs.KzgComputeBlobKzgProof.X86ValidateArgs
import Proofs.KzgComputeBlobKzgProof.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeBlobKzgProof.X86_64

open X86 (Cpu Val)
open Crypto.Baseline (Address Region BorrowScope)
open Crypto.HMACSHA256 (stackRegion regionSlice)
open Crypto.Keccak256 (byteLength)

variable {rom : Crypto.Baseline.Region → Prop}

open X86
open Crypto.ARM64.Imported (DataAccess caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append move move_effect)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.Kzg.FrPow.X86_64 (region_data)
variable {profile : Profile} {base : Val} {s u : Cpu} {size : Nat} {c : Invocation rom profile base s size}

def validateTrace (base sp : Val) : Trace :=
  [(base + 56#64,⟨.bin .add .q (.reg .r13) (.imm 8),4⟩,[]),(base + 60#64,Crypto.Poly1305.X86_64.move .rdi .r12,[]),(base + 63#64,⟨.lea .q .rsi {base := some .r13,disp := 131136},7⟩,[]),
    (base + 70#64,validateCall,[⟨true,sp - 8#64,8⟩])]

theorem validate_trace (pc : u.rip = base + 56#64) (live : u.ms = none) :
    observations (prepareValidate ++ [validateCall]) u = validateTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_validate_effect u live]
  have site : (validateReady u).rip = base + 70#64 := by
    change u.rip + 14#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [validateCall] (validateReady u) =
      [(base + 70#64,validateCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((validateReady u).rip,validateCall,[DataAccess.mk true ((validateReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [validateReady,Regs.get_set_ne]
  rw [after,prepareValidate,validateTrace]
  change [(u.rip,(⟨.bin .add .q (.reg .r13) (.imm 8),4⟩ : Instr),([] : List DataAccess)),
    ((step (⟨.bin .add .q (.reg .r13) (.imm 8),4⟩) u).rip,Crypto.Poly1305.X86_64.move .rdi .r12,([] : List DataAccess)),
    ((step (Crypto.Poly1305.X86_64.move .rdi .r12) (step (⟨.bin .add .q (.reg .r13) (.imm 8),4⟩) u)).rip,
      (⟨.lea .q .rsi {base := some .r13,disp := 131136},7⟩ : Instr),([] : List DataAccess))] ++ _ = _
  rw [Crypto.Poly1305.X86_64.step_add_operand _ _ _ _ live rfl,move_effect _ .rdi .r12 (by exact live)]
  simp only [Cpu.setRip,pc,BitVec.add_assoc] <;> rfl

theorem validate_path (h : Intact c u) (pc : u.rip = base + 56#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareValidate ++ [validateCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (validateTrace base (u.regs.get .rsp))
      (execute (prepareValidate ++ [validateCall]) u) := by
  rw [← validate_trace pc live]
  refine fragment_replay (validate_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [validate_trace pc live,validateTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl | rfl
  · cases member
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

end Crypto.Kzg.ComputeBlobKzgProof.X86_64
