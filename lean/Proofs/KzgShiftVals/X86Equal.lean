import Proofs.KzgShiftVals.X86LoopTrace
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false

namespace Crypto.Kzg.ShiftVals.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event ReportedAccess savedReg byteView)
open Crypto.P256.ModAdd.X86_64 (readLimbs)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def stepBound (n : Nat) : Nat := stepLength * n + 32

def inputArray {base : Val} (c : Invocation base) : Array Nat :=
  Array.ofFn (fun i : Fin c.n => inputResidue c i.val)

def factorResidue {base : Val} (c : Invocation base) : Nat :=
  (readLimbs c.cpu.mem (factorArea c.cpu).base).value

theorem reference_lookup {base : Val} (c : Invocation base) (i : Nat) (fit : i < c.n) :
    (referenceResidues (inputArray c) (factorResidue c))[i]? = some (expectedResidue c i) := by
  rw [reference_index, inputArray, Array.getElem?_ofFn, dif_pos fit]
  rfl

private theorem canonical_bytes (residue : Nat) (canonical : residue < Crypto.Kzg.FrSub.modulus) :
    ofLE (toLE 32 residue) = residue := by
  rw [ofLE_toLE]
  exact Nat.mod_eq_of_lt (canonical.trans (by decide +kernel))

structure Result {base : Val} (c : Entry base) (out : Cpu) : Prop where
  values : ∀ i < c.n, (referenceResidues (inputArray c.borrowed) (factorResidue c.borrowed))[i]? =
    some (readLimbs out.mem (scalarArea c.borrowed i).base).value
  byteAgreement : ∀ i < c.n,
    (reference ((inputArray c.borrowed).map (toLE 32)) (toLE 32 (factorResidue c.borrowed)))[i]? =
      some (toLE 32 (readLimbs out.mem (scalarArea c.borrowed i).base).value)
  pc : out.rip = c.cpu.mem.readSize .q (c.cpu.regs.get .rsp)
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp + 8#64
  saved : ∀ j : Fin 6, out.regs.get (savedReg j) = c.cpu.regs.get (savedReg j)
  status : out.regs.get .rax = 0#64
  live : out.ms = none
  platform : shiftPlatform out = shiftPlatform c.cpu
  memory : ∀ p, (scope base c.cpu c.n).protected p → ¬(scope base c.cpu c.n).exclusive p →
    (byteView out.mem).cells p = (byteView c.cpu.mem).cells p

abbrev Entry.Environment {base : Val} (c : Entry base) :=
  Crypto.X86_64.Environment (scope base c.cpu c.n)

theorem code_held {base : Val} (c : Invocation base) (i : Image) (j : Nat) (h : j < byteLength i.bytes) :
    (scope base c.cpu c.n).protected (i.address base + BitVec.ofNat 64 j) := by
  cases i
  · have listed : codeArea base ∈ fixedRegions base c.cpu := by simp [fixedRegions]
    exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩
  · have listed : Crypto.Kzg.FrMul.X86_64.codeRegion (multiplyBase base) ∈ fixedRegions base c.cpu := by
      simp [fixedRegions]
    exact .inl ⟨_, listed, caller_region_contains_offset _ (c.fixedValid _ listed) j h⟩

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2500000 in
theorem realize {base : Val} (c : Entry base) (env : c.Environment) {s : Cpu} {xs : List Event}
    (path : LinkedReplay base c.borrowed.authority c.cpu xs (returned s))
    (finished : LoopAt c.borrowed s c.n) (ret : Returned c.borrowed s (returned s)) :
    ∃ out, LinkedSchedule base c.authority env 0 c.cpu xs out ∧ Result c out ∧
      ∀ e ∈ xs, CallAccess (scope base c.cpu c.n) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨m, actual, held⟩ := path.scheduled env c.borrowed.permissions (code_held c.borrowed)
    0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have entry : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  have scheduleEntry : LinkedSchedule base c.authority env 0 c.cpu xs {returned s with mem := m} :=
    Eq.mp (congrArg (fun x : Cpu => LinkedSchedule base c.authority env 0 x xs {returned s with mem := m}) entry)
      actual.ambient
  have residues i (fit : i < c.n) :
      (referenceResidues (inputArray c.borrowed) (factorResidue c.borrowed))[i]? =
        some (readLimbs m (scalarArea c.borrowed i).base).value := by
    have values : readLimbs m (scalarArea c.borrowed i).base = readLimbs (returned s).mem (scalarArea c.borrowed i).base :=
      block_agrees _ (scalar_valid c.borrowed fit) (by decide : 32 ≤ 32) (fun p h =>
        same_cell_of_read (held p (Or.inr (Or.inr (scalar_inside c.borrowed fit p h)))))
    have output := congrArg (fun mem => (readLimbs mem (scalarArea c.borrowed i).base).value) ret.memory
    have proper : (readLimbs m (scalarArea c.borrowed i).base).value = expectedResidue c.borrowed i :=
      (congrArg Crypto.P256.ModAdd.Words.value values).trans (output.trans (finished.valuesDone i fit))
    exact (reference_lookup c.borrowed i fit).trans (congrArg some proper.symm)
  refine ⟨_, scheduleEntry, ⟨residues, ?_, ret.pc, ret.stack, ret.regs, ret.status, ret.live, path.keeps_platform, ?_⟩,
    path.borrowed_accesses c.borrowed.permissions⟩
  · have factor : ofLE (toLE 32 (factorResidue c.borrowed)) = factorResidue c.borrowed :=
      canonical_bytes _ c.factorCanonical
    have values : ((inputArray c.borrowed).map (toLE 32)).map ofLE = inputArray c.borrowed := by
      apply Array.ext
      · simp
      · intro i left right
        have fit : i < c.n := by simpa [inputArray] using right
        simp only [Array.getElem_map]
        apply canonical_bytes
        simpa only [inputArray, Array.getElem_ofFn] using c.valuesCanonical i fit
    intro i fit
    change (reference ((inputArray c.borrowed).map (toLE 32)) (toLE 32 (factorResidue c.borrowed)))[i]? = _
    rw [reference_from_residues, factor, values, Array.getElem?_map, residues i fit]
    rfl
  · intro p inScope outside
    have full : MemoryFrame c.cpu.mem (returned s).mem (scope base c.cpu c.n).exclusive := by
      rw [ret.memory]
      exact finished.memory
    exact (same_cell_of_read (held p inScope)).trans (full p outside)

theorem paired {base : Val} {c d : Invocation base} (same : SamePublic c d) :
    ∃ s t xs, xs.length ≤ stepBound c.n ∧
      LinkedReplay base c.authority c.cpu xs (returned s) ∧ LinkedReplay base d.authority d.cpu xs (returned t) ∧
      LoopAt c s c.n ∧ Returned c s (returned s) ∧ LoopAt d t d.n ∧ Returned d t (returned t) := by
  obtain ⟨enterS, beginS⟩ := starting_loop c
  obtain ⟨enterT, beginT⟩ := starting_loop d
  obtain ⟨s, t, middle, cost, runS, runT, endS, endT⟩ := loop_paired same beginS beginT
  obtain ⟨exitS, retS⟩ := finish_linked endS
  obtain ⟨exitT, retT⟩ := finish_linked endT
  refine ⟨s, t, _, ?_, enterS.append (runS.append exitS), ?_, endS, retS, endT, retT⟩
  · simp only [startTrace, finishTrace, List.length_append, wrapperEvents_length, cost, Nat.sub_zero, stepBound]
    have a : enter.length = 10 := rfl
    have b : seedPower.length = 11 := rfl
    have d : testIndex.length = 2 := rfl
    have e : leave.length = 9 := rfl
    omega
  · rw [start_public same, finish_public same endS endT]
    exact enterT.append (runT.append exitT)

private theorem reflexive {base : Val} (c : Invocation base) : SamePublic c c := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Entry
  Environment := Entry.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scope base c.cpu c.n
  accesses event := [ReportedAccess event.1 event.2.1 event.2.2]
  environmentAccess env tick s := env.event tick s
  permittedEnvironment env tick s := env.permitted tick s
  result := Result
  stepBound := fun c => stepBound c.n
  scheduled := fun {base} c env events out => LinkedSchedule base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    LinkedSchedule base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic := fun c d => SamePublic c.borrowed d.borrowed

namespace kzg_shift_vals

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨_, _, xs, cost, a, _, endS, retS, _, _⟩ := paired (reflexive c.borrowed)
    obtain ⟨out, run, result, permissions⟩ := realize c env a endS retS
    exact ⟨out, xs, run, cost, result, fun e seen acc member =>
      (List.mem_singleton.mp member).symm ▸ permissions e seen⟩
  · intro base c d envS envT same _
    obtain ⟨_, _, xs, _, a, b, endS, retS, endT, retT⟩ := paired same
    obtain ⟨u, runS, _, _⟩ := realize c envS a endS retS
    obtain ⟨v, runT, _, _⟩ := realize d envT b endT retT
    exact ⟨u, v, xs, xs.length, ⟨runS, rfl⟩, ⟨runT, rfl⟩⟩

#print axioms equal

end kzg_shift_vals
end Crypto.Kzg.ShiftVals.X86_64
