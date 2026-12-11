import Proofs.Ed25519PointMul.ARM64Children
import Proofs.Ed25519PointMul.ARM64Code
import Proofs.Ed25519PublicKey.ARM64LinkedBranch
import Proofs.Ed25519PublicKey.ARM64PointSelectTrace

namespace Crypto.Ed25519.PointMul.ARM64

open Arm64 Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.Poly1305.ARM64 (checkStraightLine checkStraightLine_permitted fragment_replay)
open Crypto.Ed25519.PublicKey.ARM64 (linkedBranch linkedBranch_replays observeDecoded observations_exact)

set_option maxRecDepth 16000
set_option maxHeartbeats 1000000

abbrev AddOperation := Crypto.Ed25519.PointAdd.Operation
abbrev DoubleOperation := Crypto.Ed25519.PointDouble.Operation

inductive Routine where
  | parent
  | doublePoint (op : Option DoubleOperation)
  | addPoint (op : Option AddOperation)

abbrev Word := BitVec 64

def image (base : Word) : Routine → Program
  | .parent => pointMulProgram base
  | .doublePoint op => Crypto.Ed25519.PointDouble.ARM64.image (base + BitVec.ofNat 64 doubleOffset) op
  | .addPoint op => Crypto.Ed25519.PointAdd.ARM64.image (base + BitVec.ofNat 64 addOffset) op

theorem widenImage {Kind : Type} {source : Kind → Program} {base : Word}
    {s out : State} {events : List InstructionObservation} (path : LinkedExecution source s events out)
    (route : Kind → Routine) (binds : ∀ k, source k = image base (route k)) :
    LinkedExecution (image base) s events out := by
  induction path with
  | nil s running => exact .nil s running
  | @step s out op kind events legal live site fetched tail ih =>
    exact .step (routine := route kind) legal live (binds kind ▸ site) (binds kind ▸ fetched) ih

theorem localFragment_exact {base : Word} {s : State} {off : Nat} {code : List Instr}
    (decoded : checkStraightLine pointMulProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ events, LinkedExecution (image base) s events (runDecoded code s) ∧ events.length = code.length ∧
      events = observeDecoded code s := by
  obtain ⟨events, ran⟩ := fragment_replay decoded pc text live
  exact ⟨events, replay_linked (imageAt := image base) (routine := .parent) ran (checkStraightLine_permitted decoded), ran.event_count, observations_exact ran⟩

theorem localFragment {base : Word} {s : State} {off : Nat} {code : List Instr}
    (decoded : checkStraightLine pointMulProgram off code = true)
    (pc : s.pc = base + BitVec.ofNat 64 off) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : (runDecoded code s).status = .Running) :
    ∃ events, LinkedExecution (image base) s events (runDecoded code s) ∧ events.length = code.length := by
  obtain ⟨events, ran, count, _⟩ := localFragment_exact decoded pc text live
  exact ⟨events, ran, count⟩

def doubleDelta : Word := BitVec.ofNat 64 doubleOffset - 216#64
def addDelta : Word := BitVec.ofNat 64 addOffset - 232#64

def doubleReady (s : State) : State := runDecoded mulDoubleArgs s
def addReady (s : State) : State := runDecoded mulAddArgs s
def doubleEntered (s : State) : State := linkedBranch (doubleReady s) doubleDelta
def addEntered (s : State) : State := linkedBranch (addReady s) addDelta

structure Arguments (s t : State) (routine : Bool) : Prop where
  x0 : t.readReg64 .x0 = s.sp + (if routine then 128 else 0)
  x1 : t.readReg64 .x1 = s.sp + (if routine then 256 else 128)
  x2 : routine = true → t.readReg64 .x2 = s.sp
  stack : t.sp = s.sp
  memory : t.mem = s.mem
  status : t.status = s.status
  pc : t.pc = s.pc + (if routine then 228 else 800)
  link : t.readReg64 .lr = s.pc + (if routine then 16 else 12)
  saved : ∀ r, r ≠ .x0 → r ≠ .x1 → r ≠ .x2 → r ≠ .lr → t.readReg64 r = s.readReg64 r

theorem doubleArguments (s : State) : Arguments s (doubleEntered s) false := by
  constructor
  all_goals
    simp (config := {decide := true}) [doubleEntered, doubleReady, mulDoubleArgs, linkedBranch, doubleDelta,
      runDecoded, execInstWithSvc, evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      doubleOffset, BitVec.add_assoc]
  intro r h0 h1 h2 hlr
  cases r with
  | gpr idx =>
    simp only [Reg.x0, Reg.x1, Reg.x2, Reg.lr, Reg.gpr.injEq] at h0 h1 h2 hlr
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg hlr]
  | sp => rfl
  | xzr => rfl

theorem addArguments (s : State) : Arguments s (addEntered s) true := by
  constructor
  all_goals
    simp (config := {decide := true}) [addEntered, addReady, mulAddArgs, linkedBranch, addDelta,
      runDecoded, execInstWithSvc, evalAddSub, addWithCarry64_add, State.readReg64, State.readReg,
      State.writeReg64, State.writeReg, State.advancePC, State.setPC, RegFile.read, RegFile.write,
      addOffset, BitVec.add_assoc]
  intro r h0 h1 h2 hlr
  cases r with
  | gpr idx =>
    simp only [Reg.x0, Reg.x1, Reg.x2, Reg.lr, Reg.gpr.injEq] at h0 h1 h2 hlr
    simp only [if_neg h0, if_neg h1, if_neg h2, if_neg hlr]
  | sp => rfl
  | xzr => rfl

private theorem doubleReady_pc (s : State) : (doubleReady s).pc = s.pc + 8#64 := by
  simp [doubleReady, mulDoubleArgs, runDecoded, execInstWithSvc, State.advancePC, State.writeReg,
    State.writeReg64, evalAddSub, addWithCarry64_add, BitVec.add_assoc]

private theorem addReady_pc (s : State) : (addReady s).pc = s.pc + 12#64 := by
  simp [addReady, mulAddArgs, runDecoded, execInstWithSvc, State.advancePC, State.writeReg,
    State.writeReg64, evalAddSub, addWithCarry64_add, BitVec.add_assoc]

private theorem branchFetch {base : Word} {s : State} {delta : Word}
    (path : Crypto.Ed25519.PublicKey.ARM64.BranchPath pointMulProgram base s delta) :
    (pointMulProgram base).fetch s.pc = some (.bl delta) ∧
      (pointMulProgram base).fetchMem s.mem s.pc = some (.bl delta) := by
  cases path with
  | step _ site fetched _ => exact ⟨site, fetched⟩

theorem doubleCall {base : Word} {s : State}
    (pc : s.pc = base + 208#64) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (image base) s events (doubleEntered s) ∧ events.length = 3 ∧ events = observeDecoded (mulDoubleArgs ++ [.bl doubleDelta]) s := by
  have ready : (doubleReady s).status = .Running := live
  obtain ⟨events, first, count, trace⟩ := localFragment_exact pointMul_decodes.2.2.2.2.2.1 pc text ready
  have linkPC : (doubleReady s).pc = base + 216#64 := by rw [doubleReady_pc, pc, BitVec.add_assoc]; rfl
  have last := linkedBranch_replays instructions base (doubleReady s) 216 doubleDelta
    (by decide) pointMul_decodes.2.2.2.2.2.2.1 linkPC (first.keeps_code text) ready
  obtain ⟨site, fetching⟩ := branchFetch last
  have ran : LinkedExecution (image base) (doubleReady s)
      [instructionObservation (.bl doubleDelta) (doubleReady s)] (doubleEntered s) :=
    LinkedExecution.step (imageAt := image base) (routine := Routine.parent) (.call doubleDelta) ready site fetching
      (.nil _ ((doubleArguments s).status.trans live))
  exact ⟨_, first.append ran, by rw [List.length_append, count]; rfl, by rw [trace]; rfl⟩

theorem addCall {base : Word} {s : State}
    (pc : s.pc = base + 220#64) (text : (pointMulProgram base).CodeLoaded s.mem)
    (live : s.status = .Running) :
    ∃ events, LinkedExecution (image base) s events (addEntered s) ∧ events.length = 4 ∧ events = observeDecoded (mulAddArgs ++ [.bl addDelta]) s := by
  have ready : (addReady s).status = .Running := live
  obtain ⟨events, first, count, trace⟩ := localFragment_exact pointMul_decodes.2.2.2.2.2.2.2.1 pc text ready
  have linkPC : (addReady s).pc = base + 232#64 := by rw [addReady_pc, pc, BitVec.add_assoc]; rfl
  have last := linkedBranch_replays instructions base (addReady s) 232 addDelta
    (by decide) pointMul_decodes.2.2.2.2.2.2.2.2.1 linkPC (first.keeps_code text) ready
  obtain ⟨site, fetching⟩ := branchFetch last
  have ran : LinkedExecution (image base) (addReady s)
      [instructionObservation (.bl addDelta) (addReady s)] (addEntered s) :=
    LinkedExecution.step (imageAt := image base) (routine := Routine.parent) (.call addDelta) ready site fetching
      (.nil _ ((addArguments s).status.trans live))
  exact ⟨_, first.append ran, by rw [List.length_append, count]; rfl, by rw [trace]; rfl⟩

end Crypto.Ed25519.PointMul.ARM64
