import Proofs.BlsG1Mul.ARMStandardScheduled
import Proofs.HMACSHA256.BorrowedNative

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG1Mul.ARM64.Standard
open Arm64
open Crypto.Poly1305 (Word)
open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsG1Double (pointValue coordinates readPoint decode)
open EthLib.Cryptography.Bls (G1)

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p := (∃ image : Image, ∃ offset : Nat,
      offset < (image.program base).code.length ∧
      p = (image.program base).base + BitVec.ofNat 64 offset) ∨
    (⟨base,456⟩ : Region).Contains p ∨
    (∃ image, (BlsG1Double.Standard.ARM64.imageRegion (doubleBase base) image).Contains p) ∨
    (∃ image, (BlsG1Add.Standard.ARM64.imageRegion (addBase base) image).Contains p) ∨
    (∃ op, (BlsG1Double.Standard.ARM64.constantPool (doubleBase base) op).Contains p) ∨
    (∃ op, (BlsG1Add.Standard.ARM64.constantPool (addBase base) op).Contains p) ∨
    (BlsG1Add.Standard.ARM64.onePool (addBase base)).Contains p ∨
    (entryPoint s).Contains p ∨ (entryScalar s).Contains p
  exclusive p := (outerStack s).Contains p ∨ (entryOutput s).Contains p

structure Call (base : Word) where
  cpu : State
  pc : cpu.pc = base
  loaded : (program base).CodeLoaded cpu.mem
  live : cpu.status = .Running
  aligned : cpu.spAligned = true
  memory : EntryMemory base cpu
  code : EntryCode base cpu
  canonical : BlsG1Neg.Valid (readPoint cpu.mem (cpu.readReg64 .x0))
  curve : BlsG1Double.onCurve (inputPoint cpu)
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

def Call.Environment {base : Word} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

structure Result {base : Word} (c : Call base) (out : State) : Prop where
  value : pointValue out.mem (c.cpu.readReg64 .x2) =
    coordinates (Crypto.BlsG1Mul.reference (scalarValue c.cpu) (inputPoint c.cpu))
  projective : G1.projectiveEq (decode (readPoint out.mem (c.cpu.readReg64 .x2)))
    (G1.mulNat (inputPoint c.cpu) (scalarValue c.cpu)) = true
  status : out.readReg64 .x0 = 0#64
  caller : BlsG1Double.ARM64.ReturnFacts c.cpu out
  platform : Crypto.AES128CTR.ARM64.RegisterFrame BlsG1Double.ARM64.protectedRegister c.cpu out
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

theorem output_protected {base : Word} (s : State) :
    ∀ p, (entryOutput s).Contains p → (scopeAt base s).protected p := by
  intro p hit
  exact Or.inr (Or.inr hit)

theorem same_self (s : State) : SamePublic s s := ⟨rfl,rfl,rfl,rfl,rfl⟩

theorem run_pair {base : Word} (a b : Call base) (envA : a.Environment) (envB : b.Environment)
    (same : SamePublic a.cpu b.cpu) :
    ∃ outA outB events, events.length = stepsBound ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envA 0 a.cpu events outA ∧
      Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) envB 0 b.cpu events outB ∧
      Result a outA ∧ Result b outB ∧
      (∀ e ∈ events, CallAccess (scopeAt base a.cpu) (observedAccessEvent e)) ∧
      (∀ e ∈ events, CallAccess (scopeAt base b.cpu) (observedAccessEvent e)) := by
  obtain ⟨sa,sb,outA,outB,events,pathA,pathB,runA,runB,count,cpuA,cpuB,cellsA,cellsB,
      valueA,valueB,projA,projB,platformA,platformB,retA,retB,statusA,statusB,frameA,frameB⟩ :=
    scheduled_pair same a.pc b.pc a.loaded b.loaded a.live b.live a.aligned b.aligned
      a.memory b.memory a.code b.code a.canonical b.canonical a.curve b.curve
      (scopeAt base a.cpu) (scopeAt base b.cpu) a.permissions b.permissions envA envB
      a.cpu b.cpu rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
      (output_protected a.cpu) (output_protected b.cpu)
  refine ⟨outA,outB,events,count,runA,runB,?_,?_,(generic_path pathA).borrowed_accesses a.permissions,
    (generic_path pathB).borrowed_accesses b.permissions⟩
  · refine ⟨valueA,projA,statusA,retA,platformA,?_⟩
    intro p held away
    apply frameA p held
    · intro hit; exact away (Or.inl hit)
    · intro hit; exact away (Or.inr hit)
  · refine ⟨valueB,projB,statusB,retB,platformB,?_⟩
    intro p held away
    apply frameB p held
    · intro hit; exact away (Or.inl hit)
    · intro hit; exact away (Or.inr hit)

def specification : BorrowedNative where
  State := State
  Event := InstructionObservation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun c => scopeAt _ c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := fun {base} c env events out =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Crypto.ARM64.Linked.LinkedSchedule (fun i : Image => i.program base) env 0 c.cpu events out ∧
      cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace conditional
def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out,_,events,count,run,_,result,_,access,_⟩ := run_pair c c env env (same_self c.cpu)
    exact ⟨out,events,run,count.le,result,fun e he x hx => (List.mem_singleton.mp hx).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA,outB,events,_,runA,runB,_,_,_,_⟩ := run_pair a b envA envB same
    exact ⟨outA,outB,events,events.length,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal
end conditional
end Crypto.BlsG1Mul.ARM64.Standard
