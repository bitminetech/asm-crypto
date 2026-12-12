import Models.KzgFrInverseQualifiedImage
import Proofs.KzgFrPow.ARMFPCR

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Crypto.Kzg.FrInverse.Qualified.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.Poly1305.ARM64 (routineImage decodeAt)
open Crypto.Kzg.FrPow.ARM64 (declared_instruction)
open Crypto.X25519.Mul.ARM64 (mov)
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

def literal (base : Word) : Word := base + BitVec.ofNat 64 arm64ExponentDelta
def power (base : Word) : Word := base + BitVec.ofInt 64 arm64PowerDelta
def inverseImage (base : Word) : Program := routineImage arm64Prefix base
def codeRegion (base : Word) : Region := ⟨base, 12⟩
def moveResult : Instr := mov .x2 .x1
def setExponent : Instr := .adr false .x1 (BitVec.ofNat 64 (arm64ExponentDelta - 4))
def transfer : Instr := .b (BitVec.ofInt 64 (arm64PowerDelta - 8))

def moved (s : State) : State := execute moveResult s
def loaded (s : State) : State := execute setExponent (moved s)
def entered (s : State) : State := execute transfer (loaded s)

theorem entered_pc (s : State) : (entered s).pc = power s.pc := by
  change s.pc + 4#64 + 4#64 + BitVec.ofInt 64 (arm64PowerDelta - 8) = _
  simp only [BitVec.add_assoc, power]
  congr 1

theorem entered_exponent (s : State) : (entered s).readReg64 .x1 = literal s.pc := by
  change s.pc + 4#64 + BitVec.ofNat 64 (arm64ExponentDelta - 4) = _
  simp only [BitVec.add_assoc, literal]
  congr 1

private theorem moved_effect (s : State) :
    moved s = (s.writeReg64 .x2 (s.readReg64 .x1)).advancePC := by
  simp (config := {decide := true}) [moved, moveResult, mov, execute, Arm64.execInstWithSvc,
    Arm64.execLogicalShift, Arm64.evalLogical, Arm64.shiftVal, Arm64.shift64,
    State.writeReg, State.writeReg64, State.readReg, State.readReg64, RegFile.read, RegFile.write,
    Reg.x1, Reg.x2, Reg.xzr]

theorem entered_result (s : State) : (entered s).readReg64 .x2 = s.readReg64 .x1 := by
  unfold entered loaded
  rw [moved_effect]
  rfl

inductive Image | inverse | child (image : Crypto.Kzg.FrPow.ARM64.Image)

def imageAt (base : Word) : Image → Program
  | .inverse => inverseImage base
  | .child image => Crypto.Kzg.FrPow.ARM64.imageAt (power base) image

attribute [local irreducible] power

set_option genSizeOf false in
structure Invocation (base : Word) where
  cpu : State
  pc : cpu.pc = base
  code : Arm64.Program.CodeLoaded (inverseImage base) cpu.mem
  codeValid : (codeRegion base).Valid
  child : Crypto.Kzg.FrPow.ARM64.Invocation (power base)
  childCPU : child.cpu = entered cpu
  exponent : (Crypto.Kzg.FrPow.ARM64.exponentAt child.cpu).value = inverseExponent
  codeStack : Region.Disjoint (codeRegion base) (Crypto.Kzg.FrPow.ARM64.scratchRegion child.cpu)
  codeResult : Region.Disjoint (codeRegion base) (Crypto.Kzg.FrPow.ARM64.resultRegion child.cpu)

def scope {base : Word} (c : Invocation base) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (Crypto.Kzg.FrPow.ARM64.scope (power base) c.child.cpu).shared p
  exclusive := (Crypto.Kzg.FrPow.ARM64.scope (power base) c.child.cpu).exclusive

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope c) (fun _ => True)

def stepBound : Nat := Crypto.Kzg.FrPow.ARM64.stepBound + 3

def inputBytes (s : State) : ScalarBytes := Crypto.Kzg.FrPow.ARM64.inputBytes s

def resultBytes (s out : State) : ScalarBytes :=
  toLE 32 (Crypto.P256.ModAdd.ARM64.readLimbs out.mem (s.readReg64 .x1)).value

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  returnAddress : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  success : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  equivalent : resultBytes c.cpu out = referenceBytes (inputBytes c.cpu)
  canonical : ofLE (resultBytes c.cpu out) < modulus
  decoded : decode (resultBytes c.cpu out) = Fr.inverse (decode (inputBytes c.cpu))
  frame : ∀ p, (scope c).protected p → ¬(scope c).exclusive p → out.mem.cells p = c.cpu.mem.cells p

private theorem lift_child {base : Word} {s t : State} {events : List InstructionObservation}
    (run : LinkedExecution (Crypto.Kzg.FrPow.ARM64.imageAt (power base)) s events t) :
    LinkedExecution (imageAt base) s events t := by
  induction run with
  | nil s running => exact .nil s running
  | @step before after op region tail kind running site fetched _ ih =>
      exact @LinkedExecution.step Image (imageAt base) before after op (.child region) tail
        kind running site fetched ih

def prefixTrace (s : State) : List InstructionObservation :=
  [instructionObservation moveResult s, instructionObservation setExponent (moved s),
    instructionObservation transfer (loaded s)]

private theorem prefix_path {base : Word} (c : Invocation base) :
    LinkedExecution (imageAt base) c.cpu (prefixTrace c.cpu) c.child.cpu := by
  have live : c.cpu.status = .Running := by
    have h := c.child.ready
    rw [c.childCPU] at h
    exact h
  have site0 : (inverseImage base).fetch c.cpu.pc = some moveResult :=
    declared_instruction arm64Prefix base c.cpu.pc 0 moveResult (by rw [c.pc, BitVec.sub_self]; rfl) (by decide +kernel)
  have site4 : (inverseImage base).fetch (moved c.cpu).pc = some setExponent :=
    declared_instruction arm64Prefix base (moved c.cpu).pc 4 setExponent
      (by change (c.cpu.pc + 4#64 - base).toNat = 4; rw [c.pc, address_delta]; rfl)
      (by decide +kernel)
  have site8 : (inverseImage base).fetch (loaded c.cpu).pc = some transfer :=
    declared_instruction arm64Prefix base (loaded c.cpu).pc 8 transfer
      (by change (c.cpu.pc + 4#64 + 4#64 - base).toNat = 8
          rw [c.pc, BitVec.add_assoc, address_delta]; rfl)
      (by decide +kernel)
  refine @LinkedExecution.step Image (imageAt base) c.cpu c.child.cpu moveResult .inverse _
    (.localStep (by decide +kernel)) live site0 (loaded_fetch_of_fetch c.code site0) ?_
  refine @LinkedExecution.step Image (imageAt base) (moved c.cpu) c.child.cpu setExponent .inverse _
    (.localStep (by decide +kernel)) live site4 (loaded_fetch_of_fetch c.code site4) ?_
  refine @LinkedExecution.step Image (imageAt base) (loaded c.cpu) c.child.cpu transfer .inverse _
    (.localStep (by decide +kernel)) live site8 (loaded_fetch_of_fetch c.code site8) ?_
  change LinkedExecution (imageAt base) (entered c.cpu) [] c.child.cpu
  rw [← c.childCPU]
  exact .nil _ c.child.ready

private theorem prefix_owned {base : Word} (c : Invocation base) :
    ∀ e ∈ prefixTrace c.cpu, CallAccess (scope c) (observedAccessEvent e) := by
  have fetch (offset : Nat) (fits : offset ≤ 8) (s : State) (pc : s.pc = base + BitVec.ofNat 64 offset)
      (op : Instr) (none : dataAccesses op s = []) :
      CallAccess (scope c) (observedAccessEvent (instructionObservation op s)) := by
    refine ⟨?_, ?_, fun _ h => h.elim, fun _ h => h.elim⟩
    · rintro p (⟨j, hj, rfl⟩ | ⟨a, h, _, _, _, _⟩)
      · apply Or.inl ∘ Or.inl
        change (codeRegion base).Contains (s.pc + BitVec.ofNat 64 j)
        rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
        exact caller_region_contains_offset _ c.codeValid _ (by change offset + j < 12; omega)
      · simp [instructionObservation, none] at h
    · rintro _ ⟨a, h, _, _, _, _⟩
      simp [instructionObservation, none] at h
  have a := fetch 0 (by decide) c.cpu (by simpa using c.pc) moveResult rfl
  have b := fetch 4 (by decide) (moved c.cpu)
    (by change c.cpu.pc + 4#64 = _; rw [c.pc]) setExponent rfl
  have d := fetch 8 (by decide) (loaded c.cpu)
    (by change c.cpu.pc + 4#64 + 4#64 = _; rw [c.pc, BitVec.add_assoc]; rfl) transfer rfl
  intro e found
  simp only [prefixTrace, List.mem_cons, List.not_mem_nil, or_false] at found
  rcases found with rfl | rfl | rfl <;> assumption

private def childEnvironment {base : Word} (c : Invocation base) (env : c.Environment) :
    c.child.Environment where
  advance := env.advance
  event := env.event
  cpu := env.cpu
  cells := fun tick state enabled p h => env.cells tick state enabled p (h.elim (fun x => .inl (.inr x)) Or.inr)
  accesses := by
    intro tick state enabled
    obtain ⟨reads, writes, grants, release⟩ := env.accesses tick state enabled
    refine ⟨reads, ?_, ?_, ?_⟩
    · exact fun p heldHere => writes p (heldHere.elim (fun x => .inl (.inr x)) Or.inr)
    · exact fun p heldHere => grants p (heldHere.elim (fun x => .inl (.inr x)) Or.inr)
    · exact fun p heldHere => release p (heldHere.elim (fun x => .inl (.inr x)) Or.inr)

private theorem serial {base : Word} (c : Invocation base) (env : c.Environment)
    {events : List InstructionObservation}
    (path : LinkedExecution (Crypto.Kzg.FrPow.ARM64.imageAt (power base)) c.child.cpu events (Crypto.Kzg.FrPow.ARM64.powerResult c.child.cpu))
    (length : events.length = Crypto.Kzg.FrPow.ARM64.eventCount (Crypto.Kzg.FrPow.ARM64.exponentAt c.child.cpu)) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu (prefixTrace c.cpu ++ events) out ∧ Result c out ∧
      ∀ event ∈ prefixTrace c.cpu ++ events, CallAccess (scope c) (observedAccessEvent event) := by
  obtain ⟨_, _, _, allowed⟩ := Crypto.Kzg.FrPow.ARM64.schedule c.child (childEnvironment c env) path length
  have owned : ∀ event ∈ prefixTrace c.cpu ++ events, CallAccess (scope c) (observedAccessEvent event) := by
    intro event present
    rcases List.mem_append.mp present with head | tail
    · exact prefix_owned c _ head
    · obtain ⟨read, write, grant, release⟩ := allowed _ tail
      exact ⟨fun p access => (read p access).elim (fun x => .inl (.inr x)) Or.inr, write, grant, release⟩
  obtain ⟨out, stepped, projection, cells⟩ :=
    ((prefix_path c).append (lift_child path)).scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  have childCells : SameCellsOn (Crypto.Kzg.FrPow.ARM64.scope (power base) c.child.cpu).protected (Crypto.Kzg.FrPow.ARM64.powerResult c.child.cpu).mem out.mem :=
    fun p h => cells p (h.elim (fun x => .inl (.inr x)) Or.inr)
  have result := Crypto.Kzg.FrPow.ARM64.transport_result c.child projection childCells
  have sameInput : Crypto.Kzg.FrPow.ARM64.inputBytes c.child.cpu = inputBytes c.cpu := by rw [c.childCPU]; rfl
  have sameOutput : Crypto.Kzg.FrPow.ARM64.resultBytes c.child.cpu out = resultBytes c.cpu out := by
    unfold Crypto.Kzg.FrPow.ARM64.resultBytes Crypto.Kzg.FrPow.ARM64.resultValue Crypto.Kzg.FrPow.ARM64.resultRegion resultBytes
    rw [c.childCPU, entered_result]
  have refEq : Crypto.Kzg.FrPow.referenceBytes (Crypto.Kzg.FrPow.ARM64.inputBytes c.child.cpu) (Crypto.Kzg.FrPow.ARM64.exponentBytes c.child.cpu) =
      referenceBytes (inputBytes c.cpu) := by
    unfold Crypto.Kzg.FrPow.referenceBytes Crypto.Kzg.FrPow.exponentValue Crypto.Kzg.FrPow.ARM64.exponentBytes referenceBytes
    rw [ofLE_toLE, c.exponent, Nat.mod_eq_of_lt (by decide +kernel : inverseExponent < 256 ^ 32), sameInput, inverse_power]
  have sameABI : ModeledCPUABI c.child.cpu out → ModeledCPUABI c.cpu out := by
    intro h
    rw [c.childCPU] at h
    refine ⟨?_, h.stack, h.vectors, h.fpsr, h.threadPointer⟩
    apply h.nonvolatile.trans
    funext i
    unfold entered loaded
    rw [moved_effect]
    fin_cases i <;> rfl
  refine ⟨out, stepped, ⟨?_, result.running, result.success, sameABI result.abi,
    sameOutput.symm.trans (result.equivalent.trans refEq), ?_, ?_, ?_⟩, owned⟩
  · exact result.returnAddress.trans (by rw [c.childCPU]; rfl)
  · rw [← sameOutput, Crypto.Kzg.FrPow.ARM64.resultBytes, ofLE_toLE, Nat.mod_eq_of_lt (result.canonical.trans (by decide +kernel))]
    exact result.canonical
  · rw [← sameOutput, result.decoded, Crypto.Kzg.FrPow.exponentValue, Crypto.Kzg.FrPow.ARM64.exponentBytes,
        ofLE_toLE, c.exponent, Nat.mod_eq_of_lt (by decide +kernel : inverseExponent < 256 ^ 32),
        sameInput, inverse_power]
  · intro p heldHere outside
    exact (cells p heldHere).symm.trans
      ((c.child.execute.frame p (fun h => outside (.inl h)) (fun h => outside (.inr h))).trans
        (by rw [c.childCPU]; rfl))

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := scope
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => a.cpu.sp = b.cpu.sp ∧ Crypto.Kzg.FrPow.ARM64.PublicCall a.child.cpu b.child.cpu

namespace kzg_fr_inverse

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨events, count, path, _⟩ := Crypto.Kzg.FrPow.ARM64.paired c.child c.child ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, ran, result, allowed⟩ := serial c env path count
    have bound := Crypto.Kzg.FrPow.ARM64.count_bound (Crypto.Kzg.FrPow.ARM64.exponentAt c.child.cpu)
    refine ⟨out, _, ran, ?_, result, fun e hit access member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
    change (prefixTrace c.cpu ++ events).length ≤ stepBound
    simp only [List.length_append, count, prefixTrace, List.length_cons, List.length_nil, stepBound]
    omega
  · intro base a b envA envB same profile
    obtain ⟨events, count, left, right⟩ := Crypto.Kzg.FrPow.ARM64.paired a.child b.child same.2
    obtain ⟨outA, runA, _, _⟩ := serial a envA left count
    obtain ⟨outB, runB, _, _⟩ := serial b envB right (count.trans (congrArg Crypto.Kzg.FrPow.ARM64.eventCount same.2.exponent))
    have pc : a.cpu.pc = b.cpu.pc := a.pc.trans b.pc.symm
    have prefixSame : prefixTrace a.cpu = prefixTrace b.cpu := by
      change ([⟨a.cpu.pc, a.cpu.pc + 4, a.cpu.sp, a.cpu.sp, []⟩,
        ⟨a.cpu.pc + 4, a.cpu.pc + 4 + 4, a.cpu.sp, a.cpu.sp, []⟩,
        ⟨a.cpu.pc + 4 + 4, (entered a.cpu).pc, a.cpu.sp, a.cpu.sp, []⟩] : List InstructionObservation) =
        [⟨b.cpu.pc, b.cpu.pc + 4, b.cpu.sp, b.cpu.sp, []⟩,
        ⟨b.cpu.pc + 4, b.cpu.pc + 4 + 4, b.cpu.sp, b.cpu.sp, []⟩,
        ⟨b.cpu.pc + 4 + 4, (entered b.cpu).pc, b.cpu.sp, b.cpu.sp, []⟩]
      rw [entered_pc, entered_pc, pc, same.1]
    rw [← prefixSame] at runB
    exact ⟨outA, outB, _, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_inverse

theorem referenceWithFPCR {base : Word} (c : Invocation base) (env : c.Environment) (fpcr : BitVec 32) :
    ∃ out events, Crypto.Kzg.FrPow.ARM64.FramedSchedule (imageAt base) env
      Crypto.Kzg.FrPow.ARM64.modelStep (Crypto.Kzg.FrPow.ARM64.modelEnvironment env) 0
      ⟨c.cpu, fpcr⟩ events ⟨out, fpcr⟩ ∧ events.length ≤ stepBound ∧ Result c out := by
  obtain ⟨out, events, execution, bound, result, _⟩ := kzg_fr_inverse.equal.referenceAndSafety c env
  have native : LinkedSchedule (imageAt base) env 0 c.cpu events out := execution
  exact ⟨out, events, Crypto.Kzg.FrPow.ARM64.lift_schedule native fpcr, bound, result⟩

end Crypto.Kzg.FrInverse.Qualified.ARM64
