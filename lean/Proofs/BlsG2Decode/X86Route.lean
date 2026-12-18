import Proofs.BlsG2Decode.X86Fragments
import Proofs.BlsG2Decode.X86Control
import Proofs.X86_64.OuterControl

set_option maxRecDepth 21000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Decode.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event DataByte branch_run)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)
open Crypto.BlsG1Uncompress.X86_64 (DataGrants)
open Crypto.ChaCha20.X86_64 (execute)

def predicateTest : Instr :=
  ⟨.bin .cmp .q (.mem { base := some .rsp, disp := 288#64 }) (.imm 0), 9⟩

def predicateBranch : Instr := ⟨.jcc .e 535#64, 6⟩

def flag (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp + 288#64)

theorem route_checks (adx : Bool) :
    checkFragmentIn (bytes adx) 32 [statusTest, statusBranch] = true ∧
    checkFragmentIn (bytes adx) 58 [predicateTest, predicateBranch] = true := by
  cases adx <;> decide +kernel

private theorem predicate_compare (s : Cpu) (live : s.ms = none) :
    step predicateTest s = {s with flags := Flags.sub .q (flag s) 0 s.flags, rip := s.rip + 9#64} := by
  simp [predicateTest, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, flag]

structure PredicateRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if flag s = 0 then 550#64 else 15#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_predicate_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 550#64) = true) :
    PredicateRouted s (execute [predicateTest, predicateBranch] s) := by
  let mid := step predicateTest s
  have effect := predicate_compare s live
  have check : canonical (mid.rip + BitVec.ofNat 64 6 + 535#64) = true := by
    change canonical ((step predicateTest s).rip + BitVec.ofNat 64 6 + 535#64) = true
    rw [effect, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have tested := branch_run mid .e 6 535#64 (show mid.ms = none by dsimp only [mid]; rw [effect]; exact live) check
  change PredicateRouted s (step predicateBranch mid)
  rw [predicateBranch, tested]
  dsimp only [mid]
  simp only [effect]
  refine ⟨?_, rfl, rfl, live⟩
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, BitVec.add_assoc]
  split <;> bv_omega

def statusEvents (pc : Val) : List Event :=
  [(pc, statusTest, []), (pc + 3#64, statusBranch, [])]

def predicateEvents (pc sp : Val) : List Event :=
  [(pc, predicateTest, [⟨false, sp + 288#64, 8⟩]), (pc + 9#64, predicateBranch, [])]

private theorem status_observations (s : Cpu) (live : s.ms = none) :
    observations [statusTest, statusBranch] s = statusEvents s.rip := by
  simp [statusTest, statusBranch, observations, statusEvents,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.getReg, Cpu.undefBit, Cpu.setFlags, Cpu.setRip]

private theorem predicate_observations (s : Cpu) (live : s.ms = none) :
    observations [predicateTest, predicateBranch] s = predicateEvents s.rip (s.regs.get .rsp) := by
  simp [observations, predicateEvents, predicateTest, predicateBranch,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset]
  exact congrArg Cpu.rip (predicate_compare s live)

theorem status_path {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (pc : s.rip = base + 32#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (target : canonical (base + 608#64) = true) :
    let out := execute [statusTest, statusBranch] s
    LinkedReplay (wrapperFamily adx base) rights s (statusEvents s.rip) out ∧ Routed s out := by
  have canonicalTarget : canonical (s.rip + 9#64 + 567#64) = true := by
    rw [pc, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have routed := route_status s live canonicalTarget
  have grants : DataGrants rights [statusTest, statusBranch] s := by
    simp [statusTest, statusBranch, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]
  obtain ⟨_, path⟩ := wrapper_replay (route_checks adx).1 pc image code grants routed.live
  exact ⟨(replay_observes path).trans (status_observations s live) ▸ wrapper_link path, routed⟩

theorem predicate_path {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (pc : s.rip = base + 58#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (target : canonical (base + 608#64) = true)
    (read : ∀ p, DataByte ⟨false, s.regs.get .rsp + 288#64, 8⟩ p → canonical p = true ∧ rights.readable p) :
    let out := execute [predicateTest, predicateBranch] s
    LinkedReplay (wrapperFamily adx base) rights s (predicateEvents s.rip (s.regs.get .rsp)) out ∧ PredicateRouted s out := by
  have canonicalTarget : canonical (s.rip + 550#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact target
  have routed := route_predicate_effect s live canonicalTarget
  have grants : DataGrants rights [predicateTest, predicateBranch] s := by
    simpa [predicateTest, predicateBranch, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset] using read
  obtain ⟨_, path⟩ := wrapper_replay (route_checks adx).2 pc image code grants routed.live
  exact ⟨(replay_observes path).trans (predicate_observations s live) ▸ wrapper_link path, routed⟩

#print axioms route_checks
#print axioms route_predicate_effect
#print axioms status_path
#print axioms predicate_path

end Crypto.BlsG2Decode.X86_64
