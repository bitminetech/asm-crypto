import Models.ARM64SHA256SHA
import Proofs.ARM64.ImportedAccess

namespace Crypto.ARM64.SHA

open Crypto.ARM64.Imported (DataAccess InstructionObservation)

def dataAccesses (instruction : Arm64.Instr) (s : Arm64.State) : List DataAccess :=
  match instruction with
  | .simdLdSt1Multi load q _ n r _ _ _ =>
      [⟨!load, s.readReg64 r, n * (Arm64.SimdMemSize.ofQ q).bytes⟩]
  | other => Crypto.ARM64.Imported.dataAccesses other s

structure Event where
  instruction : Arm64.Instr
  observation : InstructionObservation
  deriving DecidableEq

def observe (base : BitVec 64) (s : Arm64.State) (instruction : Arm64.Instr) : Event :=
  let next := (program base).evalInst instruction s
  ⟨instruction, ⟨s.pc, next.pc, s.sp, next.sp, dataAccesses instruction s⟩⟩

def isSimdPure : Arm64.Instr → Bool
  | .simdThreeSame q u size _ opcode _ _ => q && !u && size == 2 && (opcode == 3 || opcode == 16)
  | .simdTwoRegMisc q u size opcode _ _ => q && u && size == 0 && opcode == 0
  | .cryptoSha2Reg .. | .cryptoSha3Reg .. => true
  | _ => false

/-- Plain instructions of the leaf call, with no extern hooks or system calls. -/
def localInstruction : Arm64.Instr → Bool
  | .ret .x30 | .b .. | .bCond .. | .cbz .. | .adr .. |
    .addSubImm .. | .moveWide .. | .bitfield .. | .logicalImm .. |
    .logicalShift .. | .addSubShift .. | .addSubExt .. | .dataProc1 .. |
    .ldr .. | .str .. | .stp .. | .simdLdSt1Multi .. => true
  | i => isSimdPure i

def isReturn : Arm64.Instr → Bool
  | .ret _ => true
  | _ => false

inductive ObservedSteps (base : BitVec 64) : Arm64.State → Arm64.State → List Event → Bool → Prop where
  | done (s : Arm64.State) : ObservedSteps base s s [] false
  | step {s out : Arm64.State} {i : Arm64.Instr} {trace : List Event} {returned : Bool}
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (local_ : localInstruction i = true)
      (continue_ : isReturn i = false)
      (rest : ObservedSteps base ((program base).evalInst i s) out trace returned) :
      ObservedSteps base s out (observe base s i :: trace) returned
  | ret {s : Arm64.State} {i : Arm64.Instr}
      (running : s.status = .Running)
      (fetched : (program base).fetchMem s.mem s.pc = some i)
      (local_ : localInstruction i = true)
      (returned : isReturn i = true) :
      ObservedSteps base s ((program base).evalInst i s) [observe base s i] true

theorem ObservedSteps.erase {base s out events returned} (ran : ObservedSteps base s out events returned) :
    Arm64.Steps (program base) s out := by
  induction ran with
  | done => exact .refl _
  | step running fetched _ _ _ ih => exact .step (.exec running fetched) ih
  | ret running fetched => exact .step (.exec running fetched) (.refl _)

theorem ObservedSteps.append {base s mid out left right returned}
    (first : ObservedSteps base s mid left false) (last : ObservedSteps base mid out right returned) :
    ObservedSteps base s out (left ++ right) returned := by
  generalize h : false = stopped at first
  induction first with
  | done => exact last
  | step running fetched local_ continue_ _ ih => exact .step running fetched local_ continue_ (ih last h)
  | ret => contradiction

def ObservedExecution (base : BitVec 64) (s out : Arm64.State) (returned : Bool := false) : Prop :=
  ∃ events, ObservedSteps base s out events returned

theorem ObservedExecution.refl (base : BitVec 64) (s : Arm64.State) : ObservedExecution base s s :=
  ⟨[], .done s⟩

theorem ObservedExecution.erase {base s out returned} (ran : ObservedExecution base s out returned) :
    Arm64.Steps (program base) s out :=
  ran.elim fun _ trace => trace.erase

theorem chain {base : BitVec 64} {s mid out : Arm64.State} {returned : Bool}
    (first : ObservedExecution base s mid) (last : ObservedExecution base mid out returned) :
    ObservedExecution base s out returned := by
  obtain ⟨_, leftPath⟩ := first
  obtain ⟨_, suffix⟩ := last
  exact ⟨_, leftPath.append suffix⟩

def runObserved (base : BitVec 64) : Nat → Arm64.State → Option (Arm64.State × List Event)
  | 0, _ => none
  | n+1, s => do
    if s.status ≠ .Running then none else do
      let i ← (program base).fetchMem s.mem s.pc
      let after := (program base).evalInst i s
      if isReturn i then
        return (after, [observe base s i])
      else
        let (out, events) ← runObserved base n after
        return (out, observe base s i :: events)

theorem ObservedSteps.run {base s out events} (ran : ObservedSteps base s out events true)
    (fuel : Nat) (bound : events.length ≤ fuel) : runObserved base fuel s = some (out, events) := by
  generalize h : true = stopped at ran
  induction ran generalizing fuel with
  | done => contradiction
  | step running fetched _ continue_ rest ih =>
    cases fuel with
    | zero => simp at bound
    | succ n =>
      have small := Nat.le_of_succ_le_succ bound
      simp [runObserved, running, fetched, continue_, ih n small h]
  | ret running fetched allowed returned =>
    cases fuel with
    | zero => simp at bound
    | succ n => simp [runObserved, running, fetched, returned]


theorem observe_eq_of_public {base s t i}
    (pc : s.pc = t.pc) (sp : s.sp = t.sp)
    (nextPC : ((program base).evalInst i s).pc = ((program base).evalInst i t).pc)
    (nextSP : ((program base).evalInst i s).sp = ((program base).evalInst i t).sp)
    (access : dataAccesses i s = dataAccesses i t) :
    observe base s i = observe base t i := by
  dsimp only [observe]
  rw [pc,sp,nextPC,nextSP,access]

def PairedExecution (base : BitVec 64) (s t l r : Arm64.State) (returned : Bool := false) : Prop :=
  ∃ events, ObservedSteps base s l events returned ∧ ObservedSteps base t r events returned

theorem PairedExecution.refl {base s t} : PairedExecution base s t s t :=
  ⟨[],.done s,.done t⟩

theorem PairedExecution.append {base s t l r out other returned}
    (first : PairedExecution base s t l r)
    (last : PairedExecution base l r out other returned) :
    PairedExecution base s t out other returned := by
  obtain ⟨x,l₁,r₁⟩ := first
  obtain ⟨y,l₂,r₂⟩ := last
  exact ⟨x ++ y,l₁.append l₂,r₁.append r₂⟩

theorem ObservedSteps.same_length_unique {base s out other x y returned finished}
    (l : ObservedSteps base s out x returned) (r : ObservedSteps base s other y finished)
    (length : x.length = y.length) : out = other ∧ x = y ∧ returned = finished := by
  induction l generalizing other y finished with
  | done =>
    cases r <;> simp_all
  | step _ fetched _ continues rest ih =>
    cases r with
    | done => simp at length
    | step _ fetched' _ _ rest' =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl,rfl,rfl⟩ := ih rest' (by simpa using length)
      exact ⟨rfl,rfl,rfl⟩
    | ret _ fetched' _ returns =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      simp [continues] at returns
  | ret _ fetched _ returns =>
    cases r with
    | done => simp at length
    | step _ fetched' _ continues _ =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      simp [returns] at continues
    | ret _ fetched' _ _ =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      exact ⟨rfl,rfl,rfl⟩

theorem ObservedSteps.first_return_unique {base s out other x y}
    (l : ObservedSteps base s out x true) (r : ObservedSteps base s other y true) :
    out = other ∧ x = y := by
  generalize returnedEq : true = returned at l
  induction l generalizing other y with
  | done => contradiction
  | step _ fetched _ continues _ ih =>
    cases r with
    | step _ fetched' _ _ rest' =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      obtain ⟨rfl,rfl⟩ := ih rest' returnedEq
      exact ⟨rfl,rfl⟩
    | ret _ fetched' _ returns =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      simp [continues] at returns
  | ret _ fetched _ returns =>
    cases r with
    | step _ fetched' _ continues _ =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      simp [returns] at continues
    | ret _ fetched' _ _ =>
      obtain rfl := Option.some.inj (fetched.symm.trans fetched')
      exact ⟨rfl,rfl⟩

end Crypto.ARM64.SHA
