import Proofs.KzgComputeChallenge.X86EncodeArgs
import Proofs.KzgComputeChallenge.Ownership
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

namespace Crypto.Kzg.ComputeChallenge.X86_64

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

def encodeTrace (base sp : Val) : Trace :=
  [(base + 128#64,(⟨.lea .q .rdi {base := some .r14,disp := 131216},7⟩ : Instr),[]),(base + 135#64,⟨.lea .q .rsi {base := some .r13},4⟩,[]),
    (base + 139#64,encodeCall,[⟨true,sp - 8#64,8⟩])]

theorem encode_trace (pc : u.rip = base + 128#64) (live : u.ms = none) :
    observations (prepareEncode ++ [encodeCall]) u = encodeTrace base (u.regs.get .rsp) := by
  rw [observations_append,prepare_encode_effect u live]
  have site : (encodeReady u).rip = base + 139#64 := by
    change u.rip + 11#64 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have after : observations [encodeCall] (encodeReady u) =
      [(base + 139#64,encodeCall,[⟨true,u.regs.get .rsp - 8#64,8⟩])] := by
    change [((encodeReady u).rip,encodeCall,[DataAccess.mk true ((encodeReady u).regs.get .rsp - 8#64) 8])] = _
    rw [site]
    simp (config := {decide := true}) [encodeReady,Regs.get_set_ne]
  rw [after,prepareEncode,encodeTrace]
  change [(u.rip,(⟨.lea .q .rdi {base := some .r14,disp := 131216},7⟩ : Instr),([] : List DataAccess)),
    ((step ((⟨.lea .q .rdi {base := some .r14,disp := 131216},7⟩ : Instr)) u).rip,(⟨.lea .q .rsi {base := some .r13},4⟩ : Instr),([] : List DataAccess))] ++ _ = _
  rw [step_lea _ _ _ live rfl]
  simp only [pc,BitVec.add_assoc] <;> rfl

theorem encode_path (h : Intact c u) (pc : u.rip = base + 128#64) (live : u.ms = none)
    (sp : u.regs.get .rsp = s.regs.get .rsp - 56#64)
    (endLive : (execute (prepareEncode ++ [encodeCall]) u).ms = none) :
    LinkedReplay (family profile base) c.authority u (encodeTrace base (u.regs.get .rsp))
      (execute (prepareEncode ++ [encodeCall]) u) := by
  rw [← encode_trace pc live]
  refine fragment_replay (encode_checked profile) pc h.loaded c.image.rights ?_ endLive
  intro e seen a member
  rw [encode_trace pc live,encodeTrace] at seen
  simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
  rcases seen with rfl | rfl | rfl
  · cases member
  · cases member
  · obtain rfl := List.mem_singleton.mp member
    rw [sp]
    exact c.push_grant

end Crypto.Kzg.ComputeChallenge.X86_64
