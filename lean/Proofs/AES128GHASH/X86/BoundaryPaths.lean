import Proofs.AES128GHASH.X86.PushTrace
import Proofs.AES128GHASH.X86.PopTrace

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

private theorem frame_enter_checked : checkFragment 0 frameEnter = true := by decide +kernel
private theorem frame_return_checked : checkFragment 0xe6 frameReturn = true := by decide +kernel

private theorem frameW {base : Val} (call : Invocation base) :
    WriteWindow call.authority (frameRegion call.cpu).base 72 :=
  fun i within => call.frameWrite _ (caller_region_contains_offset _
    (stackRegion_valid _ _ call.stackSpace) i within)

private theorem frameR {base : Val} (call : Invocation base) :
    ReadWindow call.authority (frameRegion call.cpu).base 72 :=
  fun i within => call.frameRead _ (caller_region_contains_offset _
    (stackRegion_valid _ _ call.stackSpace) i within)

theorem replay_frame_enter {base : Val} (call : Invocation base) :
    ∃ events, Replay base call.authority call.cpu frameEnter events (execute frameEnter call.cpu) := by
  have data : DataGrants call.authority frameEnter call.cpu := by
    apply data_grants_of_trace frame_enter_checked
    intro a seen
    rw [frame_enter_trace _ call.live] at seen
    have atSlot (i j : Nat) (sum : j + i = 72) (fit : i + 8 ≤ 72) :
        DataPermitted call.authority ⟨true, call.cpu.regs.get .rsp - BitVec.ofNat 64 j, 8⟩ := by
      have address : (frameRegion call.cpu).base + BitVec.ofNat 64 i =
          call.cpu.regs.get .rsp - BitVec.ofNat 64 j := by
        change call.cpu.regs.get .rsp - BitVec.ofNat 64 72 + BitVec.ofNat 64 i = _
        rw [← sum, BitVec.ofNat_add, ← BitVec.sub_sub, BitVec.sub_add_cancel]
      rw [← address]
      exact write_span fit (frameW call)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl
    · exact atSlot 64 8 (by decide) (by decide)
    · exact atSlot 56 16 (by decide) (by decide)
    · exact atSlot 48 24 (by decide) (by decide)
    · exact atSlot 40 32 (by decide) (by decide)
    · exact atSlot 32 40 (by decide) (by decide)
    · exact atSlot 24 48 (by decide) (by decide)
  have pc : call.cpu.rip = base + BitVec.ofNat 64 0 := by
    change call.cpu.rip = base + 0#64
    rw [BitVec.add_zero]
    exact call.entry
  exact replay_fragment frame_enter_checked pc call.loaded call.code data
    (frame_open call.cpu call.live).2.2.2.1 call.direction

theorem replay_frame_return {base : Val} (call : Invocation base) (s : Cpu)
    (pc : s.rip = base + 0xe6#64) (image : loaded base s)
    (stack : s.regs.get .rsp = (frameRegion call.cpu).base)
    (live : s.ms = none) (endLive : (execute frameReturn s).ms = none) (df : s.flags.df = false) :
    ∃ events, Replay base call.authority s frameReturn events (execute frameReturn s) := by
  have data : DataGrants call.authority frameReturn s := by
    apply data_grants_of_trace frame_return_checked
    intro a seen
    rw [frame_return_trace s live, stack] at seen
    have atSlot (i : Nat) (fit : i + 8 ≤ 72) :
        DataPermitted call.authority ⟨false, (frameRegion call.cpu).base + BitVec.ofNat 64 i, 8⟩ :=
      read_span fit (frameR call)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at seen
    rcases seen with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact atSlot 24 (by decide)
    · exact atSlot 32 (by decide)
    · exact atSlot 40 (by decide)
    · exact atSlot 48 (by decide)
    · exact atSlot 56 (by decide)
    · exact atSlot 64 (by decide)
    · have top : (frameRegion call.cpu).base + 72#64 = (linkRegion call.cpu).base := by
        change call.cpu.regs.get .rsp - 72#64 + 72#64 = call.cpu.regs.get .rsp
        rw [BitVec.sub_add_cancel]
      rw [top]
      intro p within
      obtain ⟨i, fit, rfl⟩ := within
      exact call.linkRead _ (caller_region_contains_offset _ call.linkValid i fit)
  exact replay_fragment frame_return_checked pc image call.code data endLive df

#print axioms replay_frame_enter
#print axioms replay_frame_return
end AES128GHASH.X86_64
