import Proofs.KzgValidateG1.X86Dispatch
import Proofs.KzgValidateG1.X86Capture
import Proofs.KzgValidateG1.X86Scan

set_option maxRecDepth 22000
set_option maxHeartbeats 8000000

namespace Crypto.KzgValidateG1.X86_64

open X86 Crypto.Baseline
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFpNeg.X86_64 (localAccesses)
open Crypto.X86_64 (DataByte Event)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants tailScan scan_tail)
open Crypto.BlsG1Neg.X86_64 (observations CodeAuthority replay_observes)
open Crypto.Poly1305.X86_64 (execute_append)

def headerEvents (pc src : Val) : List Event :=
  [(pc, headerCompare, [⟨false, src, 1⟩]), (pc + 3#64, headerBranch, [])]

def tailEvents (pc : Val) : List Event := [(pc, tailTest, []), (pc + 3#64, tailBranch, [])]

private theorem header_grants (s : Cpu) (rights : Authority)
    (allowed : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx)) :
    DataGrants rights headerDecision s := by
  refine ⟨⟨[⟨false, s.regs.get .rbx, 1⟩], ?_, ?_⟩, ⟨[], rfl, by simp⟩, trivial⟩
  · simp [headerCompare, Crypto.ChaCha20.X86_64.fromReg, localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]
  · intro a belongs p seen
    obtain rfl := List.mem_singleton.mp belongs
    obtain ⟨j, fits, rfl⟩ := seen
    change j < 1 at fits
    have zero : j = 0 := by omega
    subst j
    simpa using allowed

private theorem header_events (s : Cpu) (live : s.ms = none) :
    observations headerDecision s = headerEvents s.rip (s.regs.get .rbx) := by
  simp [observations, headerEvents, headerDecision, headerCompare, headerBranch,
    Crypto.ChaCha20.X86_64.fromReg, localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, step, Cpu.stopped, live, Op.lockIllegal,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.readMem, Cpu.undefBit, Cpu.setFlags,
    Cpu.setRip, Oracle.draw]

theorem header_path {adx : Bool} {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 20#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (input : canonical (s.regs.get .rbx) = true ∧ rights.readable (s.regs.get .rbx))
    (target : canonical (base + 257#64) = true) :
    LinkedReplay (family adx base) rights s (headerEvents (base + 20#64) (s.regs.get .rbx))
      (execute headerDecision s) ∧ HeaderRouted s (execute headerDecision s) := by
  have safe : canonical (s.rip + 9#64 + 0xe4#64) = true := by
    rw [pc]
    simpa only [BitVec.add_assoc, show 20#64 + (9#64 + 0xe4#64) = 257#64 by decide] using target
  have effect := header_route s live input.1 safe
  have check : checkFragmentIn (bytes adx) 20 headerDecision = true := by cases adx <;> decide +kernel
  obtain ⟨_, run⟩ := wrapper_replay check pc image code (header_grants s rights input) effect.live
  have trace := (replay_observes run).trans (header_events s live)
  rw [pc] at trace
  exact ⟨trace ▸ wrapper_link run, effect⟩

private theorem tail_grants (s : Cpu) (rights : Authority) : DataGrants rights tailDecision s := by
  simp [tailDecision, DataGrants, tailTest, tailBranch, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

private theorem tail_events (s : Cpu) (live : s.ms = none) :
    observations tailDecision s = tailEvents s.rip := by
  simp [observations, tailEvents, tailDecision, tailTest, tailBranch, localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.getReg, Cpu.undefBit,
    Cpu.setFlags, Cpu.setRip, Cc.eval, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q, Oracle.draw]

theorem tail_path {adx : Bool} {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 66#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights) (live : s.ms = none)
    (target : canonical (base + 257#64) = true) :
    LinkedReplay (family adx base) rights s (tailEvents (base + 66#64))
      (execute tailDecision s) ∧ TailRouted s (execute tailDecision s) := by
  have safe : canonical (s.rip + 9#64 + 0xb6#64) = true := by
    rw [pc]
    simpa only [BitVec.add_assoc, show 66#64 + (9#64 + 0xb6#64) = 257#64 by decide] using target
  have effect := tail_route s live safe
  have check : checkFragmentIn (bytes adx) 66 tailDecision = true := by cases adx <;> decide +kernel
  obtain ⟨_, run⟩ := wrapper_replay check pc image code (tail_grants s rights) effect.live
  have trace := (replay_observes run).trans (tail_events s live)
  rw [pc] at trace
  exact ⟨trace ▸ wrapper_link run, effect⟩

end Crypto.KzgValidateG1.X86_64
