import Proofs.BlsG1Neg.ARM64ActualPrefix
import Proofs.BlsG1Neg.ARM64Callee

namespace Crypto.BlsG1Neg.ARM64Actual
open Crypto.ARM64.Imported
open Crypto.BlsG1Neg.ARM64 (Word branch_register)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (fullCode)
open Crypto.BlsFpNeg.ARM64.Standard.Actual (Operands readWords writeWords)

def childBase (base : Word) := base + 59136#64
def called (s : Arm64.State) := runDecoded [call] (prepared s)
def afterFp (s : Arm64.State) := runDecoded fullCode (called s)

theorem call_effect (base : Word) (s : Arm64.State) (pc : s.pc = base + 144#64) :
    runDecoded [call] s = (s.writeReg64 .lr (base + 148#64)).setPC (childBase base) := by
  simp [runDecoded, call, childBase, Arm64.execInstWithSvc, Arm64.State.advancePC, Arm64.State.setPC, pc,
    BitVec.add_assoc]

attribute [local irreducible] prepared staged
structure CallOutcome (base : Word) (initial state : Arm64.State) : Prop where
  source : state.readReg64 .x0 = initial.sp - 144#64
  destination : state.readReg64 .x1 = initial.readReg64 .x1 + 48#64
  stack : state.sp = initial.sp - 144#64
  pc : state.pc = childBase base
  link : state.readReg64 .lr = base + 148#64
  memory : state.mem = (staged initial).mem
  live : state.status = initial.status

private structure BranchResult (base : Word) (s out : Arm64.State) : Prop where
  src : out.readReg64 .x0 = s.readReg64 .x0
  dst : out.readReg64 .x1 = s.readReg64 .x1
  live : out.status = s.status
  pc : out.pc = childBase base
  link : out.readReg64 .lr = base + 148#64
  sp : out.sp = s.sp
  mem : out.mem = s.mem

private theorem branch_result (base : Word) (s : Arm64.State) (pc : s.pc = base + 144#64) :
    BranchResult base s (runDecoded [call] s) := by
  rw [call_effect base s pc]
  refine ⟨branch_register _ _ _ (by decide), branch_register _ _ _ (by decide), rfl, rfl, ?_, rfl, rfl⟩
  simp (config := {decide := true}) [Arm64.State.readReg64, Arm64.State.writeReg64,
    Arm64.State.setPC, Arm64.RegFile.read, Arm64.RegFile.write]

attribute [local irreducible] called
set_option maxRecDepth 16000 in
set_option maxHeartbeats 4000000 in
theorem call_outcome (base : Word) (s : Arm64.State) (pc : s.pc = base) (g : PrefixGrants s) :
    CallOutcome base s (called s) := by
  have p := prefix_effect s g
  have site : (prepared s).pc = base + 144#64 := by rw [p.pc, pc]
  have branch : BranchResult base (prepared s) (called s) := by
    unfold called
    exact branch_result base _ site
  exact ⟨branch.src.trans p.source, branch.dst.trans p.destination, branch.sp.trans p.stack,
    branch.pc, branch.link, branch.mem.trans p.memory, branch.live.trans p.live⟩

set_option maxRecDepth 8192 in
theorem child_effect (base : Word) (s : Arm64.State) (pc : s.pc = base) (g : PrefixGrants s)
    (ops : Operands (runDecoded Crypto.BlsFpNeg.ARM64.Standard.entryMoves (called s)))
    (valid : (readWords (staged s).mem (s.sp - 144#64)).value < Crypto.BlsFpNeg.modulus) :
    let input := readWords (staged s).mem (s.sp - 144#64)
    let out := afterFp s
    out.mem = writeWords (staged s).mem (s.readReg64 .x1 + 48#64) (Crypto.BlsFpNeg.negateWords input) ∧
      out.pc = base + 148#64 ∧ out.sp = s.sp - 144#64 ∧ out.status = s.status ∧
      out.readReg64 .x0 = 0#64 ∧ (Crypto.BlsFpNeg.negateWords input).value = Crypto.BlsFpNeg.ethlibReference input.bytes := by
  have c := call_outcome base s pc g
  have canon : (readWords (called s).mem ((called s).readReg64 .x0)).value < Crypto.BlsFpNeg.modulus := by
    rw [c.memory, c.source]; exact valid
  have child := Crypto.BlsFpNeg.ARM64.Standard.Actual.entry_serial (called s) ops canon
  simpa only [afterFp, c.memory, c.source, c.destination, c.stack, c.pc, c.link, c.live] using child

#print axioms child_effect
#print axioms call_outcome
end Crypto.BlsG1Neg.ARM64Actual
