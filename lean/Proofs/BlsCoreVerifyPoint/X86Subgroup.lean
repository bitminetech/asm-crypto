import Proofs.BlsCoreVerifyPoint.X86Branches
import Proofs.X86_64.OuterControl

set_option autoImplicit false
set_option maxRecDepth 32000
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsCoreVerifyPoint.X86_64.Wrapper

open Crypto.BlsCoreVerifyPoint.Image
open Crypto.Baseline (Address)
open X86 Crypto.Baseline
open Crypto.BlsG1Uncompress.X86_64 (DataGrants wrapper_observations_length)
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority observations replay_observes)


open Crypto.X86_64 (DataByte branch_run)
open Crypto.ChaCha20.X86_64 (fromReg)

def predicateTest : Instr :=
  ⟨.bin .cmp .q (.mem (fromReg .rsp)) (.imm 0), 5⟩

def predicateBranch : Instr := ⟨.jcc .e 584#64, 6⟩

def flag (s : Cpu) : Val := s.mem.readSize .q (s.regs.get .rsp)

theorem predicate_checked (adx : Bool) :
    checkFragment adx 76 [predicateTest, predicateBranch] = true := by
  cases adx <;> decide +kernel

private theorem predicate_compare (s : Cpu) (live : s.ms = none) :
    step predicateTest s = {s with flags := Flags.sub .q (flag s) 0 s.flags, rip := s.rip + 5#64} := by
  simp [predicateTest, X86.step, Cpu.stopped, live, wellFormed2, Operand.isMem, Cpu.readOperand,
    Cpu.readMem, Cpu.setFlags, Cpu.setRip, Ea.addr, Ea.offset, fromReg, flag]

structure PredicateRouted (s t : Cpu) : Prop where
  pc : t.rip = s.rip + (if flag s = 0 then 595#64 else 11#64)
  registers : t.regs = s.regs
  memory : t.mem = s.mem
  live : t.ms = none

theorem route_predicate_effect (s : Cpu) (live : s.ms = none)
    (target : canonical (s.rip + 595#64) = true) :
    PredicateRouted s (execute [predicateTest, predicateBranch] s) := by
  let mid := step predicateTest s
  have effect := predicate_compare s live
  have check : canonical (mid.rip + BitVec.ofNat 64 6 + 584#64) = true := by
    change canonical ((step predicateTest s).rip + BitVec.ofNat 64 6 + 584#64) = true
    rw [effect, BitVec.add_assoc, BitVec.add_assoc]
    exact target
  have tested := branch_run mid .e 6 584#64 (show mid.ms = none by dsimp only [mid]; rw [effect]; exact live) check
  change PredicateRouted s (step predicateBranch mid)
  rw [predicateBranch, tested]
  dsimp only [mid]
  simp only [effect]
  refine ⟨?_, rfl, rfl, live⟩
  simp [Cc.eval, Flags.sub, Flags.fromResult, Flags.subResult, Value.isZero, BitVec.add_assoc]
  split <;> bv_omega

def predicateEvents (pc sp : Val) : List Event :=
  [(pc, predicateTest, [⟨false, sp, 8⟩]), (pc + 5#64, predicateBranch, [])]

private theorem predicate_observations (s : Cpu) (live : s.ms = none) :
    observations [predicateTest, predicateBranch] s = predicateEvents s.rip (s.regs.get .rsp) := by
  simp [observations, predicateEvents, predicateTest, predicateBranch,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess,
    Ea.addr, Ea.offset, fromReg]
  exact congrArg Cpu.rip (predicate_compare s live)

theorem predicate_path {adx : Bool} {base : Val} {rights : Authority} {s : Cpu}
    (pc : s.rip = base + 76#64) (image : loaded (bytes adx) base s)
    (code : CodeAuthority (bytes adx) base rights)
    (live : s.ms = none) (target : canonical (base + 671#64) = true)
    (read : ∀ p, DataByte ⟨false, s.regs.get .rsp, 8⟩ p → canonical p = true ∧ rights.readable p) :
    let out := execute [predicateTest, predicateBranch] s
    LinkedReplay (profileWrapperFamily adx base) rights s (predicateEvents s.rip (s.regs.get .rsp)) out ∧ PredicateRouted s out := by
  have canonicalTarget : canonical (s.rip + 595#64) = true := by
    rw [pc, BitVec.add_assoc]
    exact target
  have routed := route_predicate_effect s live canonicalTarget
  have grants : DataGrants rights [predicateTest, predicateBranch] s := by
    simpa [predicateTest, predicateBranch, DataGrants, Crypto.BlsFpNeg.X86_64.localAccesses,
      Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, Ea.addr, Ea.offset, fromReg] using read
  obtain ⟨_, path⟩ := wrapper_replay_image (predicate_checked adx) pc image code grants routed.live
  exact ⟨(replay_observes path).trans (predicate_observations s live) ▸ profile_wrapper_linked path, routed⟩

#print axioms predicate_checked
#print axioms route_predicate_effect
#print axioms predicate_path

end Crypto.BlsCoreVerifyPoint.X86_64.Wrapper
