import Proofs.BlsFpAdd.ARMStandardEqual
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Ed25519FeMul.ARM64AmbientSchedule

set_option maxRecDepth 10000
set_option maxHeartbeats 12000000

namespace Crypto.BlsFpAdd.ARM64.Standard

open Crypto.Baseline Crypto.ARM64.Imported
open Crypto.X25519.Add (Word)
open Crypto.BlsFpNeg (Words modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords nthWord)
open Crypto.BlsFpSub.ARM64 (Reads Writes inputs constants)
open Crypto.Kzg.FrSub.ARM64 (publicArgsFor)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.Poly1305.ARM64 (Replay ScheduledExecution checkStraightLine_permitted checkStraightLine fragment_replay)
open Crypto.AES128CTR.ARM64 (PublicRegisters nativeSaved decoded_register_frame)

open Crypto.Kzg.FrSub.ARM64 (trace_of_public_for)
open Crypto.Poly1305.ARM64 (routineImage)

attribute [local irreducible] fullCode

namespace Ambient


open Crypto.BlsFp12Mul.ARM64 (view view_mem code_view view_scoped restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private noncomputable def clipped {base : Address} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu,
    pc := c.pc,
    live := c.live,
    standardCode := ?_,
    codeExtent := c.codeExtent,
    constantsExtent := c.constantsExtent,
    constantsMatch := ?_,
    leftValid := ?_,
    rightValid := ?_,
    resultExtent := c.resultExtent,
    leftExtent := c.leftExtent,
    rightExtent := c.rightExtent,
    resultLeftDisjoint := c.resultLeftDisjoint,
    resultRightDisjoint := c.resultRightDisjoint,
    codeDisjoint := c.codeDisjoint,
    constantsDisjoint := c.constantsDisjoint,
    alignedResult := c.alignedResult,
    alignedLeft := c.alignedLeft,
    alignedRight := c.alignedRight,
    alignedConstants := c.alignedConstants,
    alignedStack := c.alignedStack,
    alignedReturn := c.alignedReturn,
    readLeft := ?_,
    readRight := ?_,
    readConstants := ?_,
    writeResult := ?_,
    permissions := ?_ }

  · rw [view_mem]
    apply code_view c.standardCode
    intro i hi
    exact .inl (.inl (caller_region_contains_offset _ c.codeExtent i
      (by simpa [program, routineImage, imageRegion] using hi)))
  · simpa only [view_mem, readWords, restricted_read64] using c.constantsMatch
  · simpa only [leftAddr, view_mem, readWords, restricted_read64] using c.leftValid
  · simpa only [rightAddr, view_mem, readWords, restricted_read64] using c.rightValid
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inl hp, fun hit => c.resultLeftDisjoint p ⟨hit, hp⟩⟩))) (c.readLeft p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr ⟨.inr hp, fun hit => c.resultRightDisjoint p ⟨hit, hp⟩⟩))) (c.readRight p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl hp))) (c.readConstants p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writeResult p hp)
  · rw [view_mem]
    exact view_scoped sc c.cpu.mem

def Environment {base : Address} (c : Call base) :=
  BorrowEnvironment (scopeAt base c.cpu) (fun _ => True)

private theorem scheduled {base : Address} (c : Call base) (env : Environment c) :
    ∃ out events, Replay (program base) c.cpu standardCode events (runDecoded fullCode c.cpu) ∧
      ScheduledExecution (program base) env 0 c.cpu events out ∧
      events.length ≤ 39 ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (observedAccessEvent e) := by
  obtain ⟨events, path⟩ := native_path c
  let small := clipped c
  obtain ⟨smallEvents, smallPath⟩ := native_path small.toCall
  have same : PublicRegisters (publicArgsFor 16 false) small.cpu c.cpu :=
    ⟨rfl, rfl, fun _ _ => rfl⟩
  have owned := smallPath.borrowed_accesses straight_line small.permissions
  rw [public_trace smallPath path same] at owned
  obtain ⟨out, native, cpus, cells⟩ := Crypto.Ed25519.FeMul.ARM64.scheduled_owned
    path straight_line env owned 0 c.cpu rfl (fun _ _ => rfl)
  exact ⟨out, events, path, native, steps_bound path,
    transport_result c (serial_result c) cpus cells, owned⟩

def specification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := Call
  Environment := Environment
  Profile := fun _ => InstructionObservation → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := Result
  stepBound := fun _ => 39
  scheduled := fun {base} c env events out => ScheduledExecution (program base) env 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    ScheduledExecution (program base) env 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := PublicRegisters (publicArgsFor 16 false) a.cpu b.cpu

namespace bls_fp_add_standard

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun run => run.1)
  · intro base c env
    obtain ⟨out, events, _, native, bound, result, owned⟩ := scheduled c env
    exact ⟨out, events, native, bound, result, fun e he a ha => (List.mem_singleton.mp ha).symm ▸ owned e he⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, eventsA, pathA, nativeA, _, _, _⟩ := scheduled a envA
    obtain ⟨outB, eventsB, pathB, nativeB, _, _, _⟩ := scheduled b envB
    rw [← public_trace pathA pathB same] at nativeB
    exact ⟨outA, outB, eventsA, (eventsA.map profile).sum, ⟨nativeA, rfl⟩, ⟨nativeB, rfl⟩⟩

#print axioms equal

end bls_fp_add_standard

end Ambient
end Crypto.BlsFpAdd.ARM64.Standard
