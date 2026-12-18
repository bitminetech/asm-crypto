import Proofs.BlsSimpleSwu.X86SignBranch
import Proofs.BlsSimpleSwu.X86ReturnReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 3500000
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_replay_image)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)

def signEvents (pc sp : Val) : List Event :=
  [(pc, signMove, [⟨false, sp + 864#64, 8⟩]),
    (pc + 8#64, signCompare, [⟨false, sp + 872#64, 8⟩]), (pc + 16#64, signBranch, [])]

theorem sign_events (s : Cpu) (live : s.ms = none) :
    observations signTest s = signEvents s.rip (s.regs.get .rsp) := by
  have tail (t : Cpu) (active : t.ms = none) :
      observations [signCompare, signBranch] t =
        [(t.rip, signCompare, [⟨false, t.regs.get .rsp + 872#64, 8⟩]),
          (t.rip + 8#64, signBranch, [])] := by
    simp [signCompare, signBranch, observations, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, active,
      Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.setFlags, Cpu.setRip, fromReg, Ea.addr, Ea.offset]
  rw [sign_code, observations, sign_move s live, tail _ (by exact live)]
  simp (config := {decide := true}) [signEvents, signMove, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, fromReg, Ea.addr, Ea.offset,
    Regs.get_set_ne, BitVec.add_assoc]

def SignReads (rights : Authority) (s : Cpu) : Prop :=
  ∀ off ∈ [864#64, 872#64], ∀ p, DataByte ⟨false, s.regs.get .rsp + off, 8⟩ p →
    canonical p = true ∧ rights.readable p

theorem sign_grants {rights : Authority} (s : Cpu) (live : s.ms = none) (read : SignReads rights s) :
    DataGrants rights signTest s := by
  apply grants_from_events
  · intro e he a ha p hit
    rw [sign_events s live, signEvents] at he
    simp only [List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl
    · obtain rfl := List.mem_singleton.mp ha
      exact read 864 (by simp) p hit
    · obtain rfl := List.mem_singleton.mp ha
      exact read 872 (by simp) p hit
    · cases ha
  · exact checked_supported (signTest_checked false)

structure Compared (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if s.mem.readSize .q (s.regs.get .rsp + 864#64) =
    s.mem.readSize .q (s.regs.get .rsp + 872#64) then 39#64 else 18#64)
  kept : ∀ r, r ≠ .rax → t.regs.get r = s.regs.get r
  memory : t.mem = s.mem
  live : t.ms = none

theorem sign_effect (s : Cpu) (live : s.ms = none) (target : canonical (s.rip + 39#64) = true) :
    Compared s (execute signTest s) := by
  rw [sign_code]
  have a := sign_move s live
  have b := route_sign (step signMove s) (by rw [a]; exact live)
    (by rw [a]; simp [BitVec.add_assoc, target])
  change Compared s (execute [signCompare,signBranch] (step signMove s))
  refine ⟨?_, ?_, b.memory.trans (by rw [a]), b.live⟩
  · rw [b.pc, a]
    simp (config := {decide := true}) [Regs.get_set_ne, Regs.get_set_same, BitVec.add_assoc]
    split <;> rfl
  · intro r ne
    rw [b.registers, a]
    exact Regs.get_set_ne _ _ _ _ (Ne.symm ne)

theorem sign_replay (fast : Bool) {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 1120#64) (live : s.ms = none)
    (image : loaded (instructions fast) base s)
    (code : CodeAuthority (instructions fast) base rights)
    (read : SignReads rights s) (target : canonical (base + 1159#64) = true) :
    LinkedReplay (profileWrapperFamily fast base) rights s
      (signEvents (base + 1120#64) (s.regs.get .rsp)) (execute signTest s) ∧
      Compared s (execute signTest s) := by
  have done := sign_effect s live (by rw [pc, BitVec.add_assoc]; exact target)
  obtain ⟨ev,path⟩ := wrapper_replay_image (signTest_checked fast) pc image code (sign_grants s live read) done.live
  have trace := replay_observes path
  rw [sign_events _ live, pc] at trace
  rw [trace] at path
  exact ⟨profile_wrapper_linked path,done⟩

#print axioms sign_events
#print axioms sign_grants
#print axioms sign_effect
#print axioms sign_replay

end Crypto.BlsSimpleSwu.X86_64
