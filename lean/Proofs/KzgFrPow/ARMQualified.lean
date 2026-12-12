import Proofs.KzgFrPow.ARMBorrowed
import Proofs.KzgFrPow.ARMPublicRun
import Proofs.KzgFrPow.ARMPublicFinish
import Proofs.KzgFrPow.ARMRegisters
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4200000

namespace Crypto.Kzg.FrPow.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ChaCha20.ARM64 (execute)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_read64)
open Crypto.Kzg.FrSub (ScalarBytes modulus)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Base.ByteOrder (toLE ofLE_toLE)
open EthLib.Cryptography.Bls (Fr)

def stepBound : Nat := 24 + 1537 + 453 * 256 + 15

def eventCount (e : ExponentWords) : Nat := mainCount e + 15

theorem paired {base : Word} (a b : Invocation base) (pub : PublicCall a.cpu b.cpu) :
    ∃ events, events.length = eventCount (exponentAt a.cpu) ∧ LinkedExecution (imageAt base) a.cpu events (powerResult a.cpu) ∧
      LinkedExecution (imageAt base) b.cpu events (powerResult b.cpu) := by
  obtain ⟨head, count, beforeA, beforeB⟩ := paired_main a b pub
  obtain ⟨tail, fixed, afterA, afterB⟩ := paired_finish a b pub
  refine ⟨head ++ tail, ?_, beforeA.append afterA, beforeB.append afterB⟩
  rw [List.length_append, fixed, count]
  rfl

theorem count_bound (e : ExponentWords) : eventCount e ≤ stepBound := by
  have scan := scan_count_bound e 256
  have rounds := rounds_count_bound e (FrPow.rounds e.value 256)
  have fit := rounds_le e.value 256
  unfold eventCount mainCount stepBound
  omega

private theorem fetched_decode (program : Program) (s : State) (op : Instr)
    (fetched : program.fetchMem s.mem s.pc = some op) : Arm64.decode (s.mem.read32 s.pc) = some op := by
  unfold Program.fetchMem at fetched
  split at fetched
  · contradiction
  split at fetched
  · contradiction
  split at fetched
  · contradiction
  exact fetched

private theorem equal_count_trace {base : Word} {s t u : State} {a b : List InstructionObservation}
    (left : LinkedExecution (imageAt base) s a t) (right : LinkedExecution (imageAt base) s b u)
    (size : a.length = b.length) : a = b := by
  induction left generalizing b u with
  | nil =>
    cases right with
    | nil => rfl
    | step => simp at size
  | @step s t op region events allowed live site fetch later ih =>
    cases right with
    | nil => simp at size
    | @step _ _ other otherRegion instructions _ _ _ fetched rest =>
      have same : op = other := Option.some.inj
        ((fetched_decode _ _ _ fetch).symm.trans (fetched_decode _ _ _ fetched))
      subst other
      rw [List.length_cons, List.length_cons] at size
      exact congrArg (instructionObservation op s :: ·) (ih rest (Nat.succ.inj size))

def Invocation.Environment {base : Word} (c : Invocation base) :=
  BorrowEnvironment (scope base c.cpu) (fun _ => True)

def inputBytes (s : State) : ScalarBytes := toLE 32 (inputValue s)
def exponentBytes (s : State) : ScalarBytes := toLE 32 (exponentAt s).value
def resultBytes (s out : State) : ScalarBytes := toLE 32 (resultValue s out)

structure Result {base : Word} (c : Invocation base) (out : State) : Prop where
  returnAddress : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  success : out.readReg64 .x0 = 0#64
  abi : ModeledCPUABI c.cpu out
  equivalent : resultBytes c.cpu out = referenceBytes (inputBytes c.cpu) (exponentBytes c.cpu)
  canonical : resultValue c.cpu out < modulus
  decoded : FrInverse.decode (resultBytes c.cpu out) =
    Fr.powNat (FrInverse.decode (inputBytes c.cpu)) (exponentValue (exponentBytes c.cpu))
  frame : ∀ p, (scope base c.cpu).protected p → ¬(scratchRegion c.cpu).Contains p →
    ¬(resultRegion c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p

private theorem output_from_cells {base : Word} {c : Invocation base} {m n : Arm64.Memory}
    (cells : SameCellsOn (scope base c.cpu).protected m n) :
    readLimbs m (resultRegion c.cpu).base = readLimbs n (resultRegion c.cpu).base := by
  have limb (off : Nat) (fits : off + 8 ≤ 32) :
      m.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) =
      n.read64 ((resultRegion c.cpu).base + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro i
    apply cells
    exact .inr (.inr (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact caller_region_contains_offset _ c.resultValid _ (by change off + i.val < 32; have := i.isLt; omega)))
  have low := limb 0 (by decide)
  simp only [BitVec.add_zero] at low
  unfold readLimbs
  rw [low, limb 8 (by decide), limb 16 (by decide), limb 24 (by decide)]

private theorem output_equivalence (s : State) (raw : Nat) (value :
    raw = FrInverse.encodeValue (Fr.powNat (FrInverse.decodeValue (inputValue s)) (exponentAt s).value)) :
    toLE 32 raw = referenceBytes (inputBytes s) (exponentBytes s) := by
  have baseFit : inputValue s < 256 ^ 32 := (readLimbs s.mem (baseRegion s).base).value_lt
  have expFit : (exponentAt s).value < 256 ^ 32 := limbs_fit (readLimbs s.mem (exponentRegion s).base)
  rw [value, referenceBytes, FrInverse.encode, FrInverse.decode, inputBytes, exponentBytes, exponentValue,
    ofLE_toLE, ofLE_toLE, Nat.mod_eq_of_lt baseFit, Nat.mod_eq_of_lt expFit]

private theorem transport_result {base : Word} (c : Invocation base) {out : State}
    (cpu : CPUProjection (powerResult c.cpu) = CPUProjection out)
    (cells : SameCellsOn (scope base c.cpu).protected (powerResult c.cpu).mem out.mem) : Result c out := by
  have serial := c.execute
  have abi := serial.abi
  have reg (r : Reg) : out.readReg64 r = (powerResult c.cpu).readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s => s.readReg64 r) cpu).symm
  have sameResult : resultValue c.cpu out = resultValue c.cpu (powerResult c.cpu) :=
    congrArg Crypto.P256.ModAdd.Words.value (output_from_cells (c := c) cells).symm
  have raw := sameResult.trans serial.raw
  have stack : out.sp = c.cpu.sp := (congrArg State.sp cpu).symm.trans serial.sp
  refine ⟨(congrArg State.pc cpu).symm.trans serial.pc, (congrArg State.status cpu).symm.trans serial.running,
    (reg _).trans serial.success, ⟨?_, stack, (congrArg State.vregs cpu).symm.trans abi.vectors,
      (congrArg State.fpsr cpu).symm.trans abi.fpsr, (congrArg State.tpidrEl0 cpu).symm.trans abi.threadPointer⟩,
    output_equivalence _ _ raw, sameResult ▸ serial.canonical, ?_, ?_⟩
  · funext i
    exact (reg _).trans (congrFun abi.nonvolatile i)
  · have fits : (exponentAt c.cpu).value < 256 ^ 32 := c.exponent_fits
    have words : exponentValue (exponentBytes c.cpu) = (exponentAt c.cpu).value := by
      simp only [exponentValue, exponentBytes, ofLE_toLE, Nat.mod_eq_of_lt fits]
    have value := serial.decoded
    rw [← sameResult] at value
    rw [words]
    exact value
  · intro p held outsideStack outsideResult
    exact (cells p held).symm.trans (serial.frame p outsideStack outsideResult)

private theorem borrowed_public {base : Word} (c : Invocation base) : PublicCall c.cpu c.borrowed.cpu :=
  ⟨rfl, rfl, rfl, rfl, rfl, c.borrowed_exponent.symm⟩

theorem schedule {base : Word} (c : Invocation base) (env : c.Environment)
    {events : List InstructionObservation}
    (path : LinkedExecution (imageAt base) c.cpu events (powerResult c.cpu))
    (size : events.length = eventCount (exponentAt c.cpu)) :
    ∃ out, LinkedSchedule (imageAt base) env 0 c.cpu events out ∧ Result c out ∧
      ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) := by
  obtain ⟨view, count, original, restricted⟩ := paired c c.borrowed (borrowed_public c)
  have limits := restricted_scope (scope base c.cpu) c.cpu.mem
  have same := equal_count_trace path original (size.trans count.symm)
  have owned : ∀ event ∈ events, CallAccess (scope base c.cpu) (observedAccessEvent event) :=
    same.symm ▸ restricted.borrowed_accesses ⟨limits.read, limits.exec, limits.write⟩
  obtain ⟨out, walked, projections, cells⟩ := path.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, walked, transport_result c projections cells, owned⟩

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepBound
  scheduled := fun {base} c env seen out => LinkedSchedule (imageAt base) env 0 c.cpu seen out
  costed := fun {base} c env profile seen out cost =>
    LinkedSchedule (imageAt base) env 0 c.cpu seen out ∧ cost = (seen.map profile).sum
  samePublic := fun a b => PublicCall a.cpu b.cpu

namespace kzg_fr_pow

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨events, bound, path, _⟩ := paired c c ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨out, ran, result, allowed⟩ := schedule c env path bound
    exact ⟨out, events, ran, bound.trans_le (count_bound _), result, fun e hit access member => (List.mem_singleton.mp member).symm ▸ allowed e hit⟩
  · intro base a b envA envB same profile
    obtain ⟨events, bound, left, right⟩ := paired a b same
    obtain ⟨outA, runA, _, _⟩ := schedule a envA left bound
    obtain ⟨outB, runB, _, _⟩ := schedule b envB right (bound.trans (congrArg eventCount same.exponent))
    exact ⟨outA, outB, events, _, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

#print axioms equal

end kzg_fr_pow
end Crypto.Kzg.FrPow.ARM64
