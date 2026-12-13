import Proofs.Poly1305.EmitReference
import Proofs.Poly1305.X86EmitPath
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.Poly1305.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset read8_of_cell)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_word writeWords_outside)
open Crypto.X86_64 (byteView byteView_read Environment Event ReportedAccess)
open Crypto.ChaCha20 (readBytes)
open Crypto.ChaCha20.X86_64 (execute)

def emitStateRegion (s : Cpu) : Region := ⟨emitImage.source s, 64⟩
def tagRegion (s : Cpu) : Region := ⟨emitImage.target s, 16⟩
def emitLinkRegion (s : Cpu) : Region := ⟨linkPtr s, 8⟩
def emitImageRegion (base : Val) : Region := ⟨base, Crypto.Keccak256.byteLength emitInstructions⟩

def emitScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (emitStateRegion s).Contains p ∨ (emitLinkRegion s).Contains p ∨ (emitImageRegion base).Contains p
  exclusive p := (tagRegion s).Contains p

structure EmitInvocation (base : Val) where
  cpu : Cpu
  pc : cpu.rip = base
  image : loaded emitInstructions base cpu
  live : cpu.ms = none
  returnCanonical : canonical (cpu.mem.readSize .q (linkPtr cpu)) = true
  stackAligned : (linkPtr cpu).toNat % 16 = 8
  stateAligned : (emitImage.source cpu).toNat % 8 = 0
  tagAligned : (emitImage.target cpu).toNat % 8 = 0
  stateExtent : (emitStateRegion cpu).Valid
  tagExtent : (tagRegion cpu).Valid
  linkExtent : (emitLinkRegion cpu).Valid
  imageExtent : (emitImageRegion base).Valid
  tagState : (tagRegion cpu).Disjoint (emitStateRegion cpu)
  tagLink : (tagRegion cpu).Disjoint (emitLinkRegion cpu)
  tagImage : (tagRegion cpu).Disjoint (emitImageRegion base)
  authority : Authority
  grants : LeafGrants emitImage base authority cpu
  reduced : stateAccumulator (byteView cpu.mem) (emitImage.source cpu) < 2 * modulus

def EmitInvocation.Environment {base : Val} (call : EmitInvocation base) :=
  Crypto.X86_64.Environment (emitScope base call.cpu)

structure EmitResult {base : Val} (call : EmitInvocation base) (out : Cpu) : Prop where
  tag : EmitTagMatches (byteView call.cpu.mem) (emitImage.source call.cpu)
    (readBytes (byteView out.mem) (emitImage.target call.cpu) 16)
  status : out.regs.get .rax = 0#64
  serialMemory : byteView (execute emitProgram call.cpu).mem = emitMemory call.cpu
  returns : out.rip = call.cpu.mem.readSize .q (linkPtr call.cpu)
  stack : out.regs.get .rsp = linkPtr call.cpu + 8#64
  live : out.ms = none
  registers : ∀ r ∉ .rsp :: emitClobbered, out.regs.get r = call.cpu.regs.get r
  xmm : out.xmm = call.cpu.xmm
  fs : out.fsBase = call.cpu.fsBase
  gs : out.gsBase = call.cpu.gsBase
  mmx : out.mmx = call.cpu.mmx
  mxcsr : out.mxcsr = call.cpu.mxcsr
  unchanged : ∀ p, (emitScope base call.cpu).protected p → ¬(tagRegion call.cpu).Contains p →
    out.mem.read p = call.cpu.mem.read p

attribute [local irreducible] emitProgram emitPrefix

set_option maxRecDepth 16384 in
set_option maxHeartbeats 5700000 in
private theorem scheduled_emit {base : Val} (call : EmitInvocation base) (env : call.Environment) :
    ∃ out obs, Replay emitInstructions base call.authority call.cpu emitProgram obs (execute emitProgram call.cpu) ∧
      ScheduledExecution emitInstructions base call.authority env 0 call.cpu obs out ∧
      obs.length ≤ 17 ∧ EmitResult call out ∧
      ∀ e ∈ obs, CallAccess (emitScope base call.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have apart (j : Fin 8) : 16 ≤ (linkPtr call.cpu + BitVec.ofNat 64 j.val - emitImage.target call.cpu).toNat := by
    apply caller_outside_delta (tagRegion call.cpu) call.tagExtent
    intro inside
    exact call.tagLink _ ⟨inside, caller_region_contains_offset _ call.linkExtent j.val j.isLt⟩
  obtain ⟨memory, returns, stack, live, regs, xmm, fs, gs, mmx, mxcsr⟩ :=
    emit_serial call.cpu call.live call.returnCanonical apart
  have code (i : Nat) (inside : i < Crypto.Keccak256.byteLength emitInstructions) :
      (emitScope base call.cpu).protected (base + BitVec.ofNat 64 i) :=
    .inl (.inr (.inr (caller_region_contains_offset _ call.imageExtent i inside)))
  obtain ⟨obs, replay, footprint⟩ := emit_replay_with_accesses call.cpu call.pc call.image call.live call.grants
    code
    (fun j h => .inl (.inl (caller_region_contains_offset _ call.stateExtent j h)))
    (fun j h => .inl (.inr (.inl (caller_region_contains_offset _ call.linkExtent j h))))
    (fun j h => caller_region_contains_offset _ call.tagExtent j h)
    (fun j h exclusive => call.tagImage _ ⟨exclusive, caller_region_contains_offset _ call.imageExtent j h⟩)
  obtain ⟨m, scheduled, same⟩ := replay.scheduled_accesses env footprint code 0 call.cpu.mem (KeepsBorrowed.refl _ _)
  let final := execute emitProgram call.cpu
  let out : Cpu := {final with mem := m}
  let p := emitImage.target call.cpu
  let words := tagWords (byteView call.cpu.mem) (emitImage.source call.cpu)
  have readback (i : Nat) (hi : i < 2) : (byteView out.mem).read64 (p + BitVec.ofNat 64 (8 * i)) = tagDigit words i := by
    trans (byteView final.mem).read64 (p + BitVec.ofNat 64 (8 * i))
    · apply read64_eq_of_cells
      intro j
      have held := caller_region_contains_offset _ call.tagExtent (8 * i + j.val) (by
        change 8 * i + j.val < 16
        have := j.isLt
        omega)
      change (tagRegion call.cpu).Contains (p + BitVec.ofNat 64 (8 * i + j.val)) at held
      rw [BitVec.ofNat_add, ← BitVec.add_assoc] at held
      have agreement := same _ (.inr held)
      change m.read _ = final.mem.read _ at agreement
      simp only [out, byteView, Arm64.Memory.ofFn, agreement]
    · change (byteView (execute emitProgram call.cpu).mem).read64 _ = _
      rw [memory]
      exact writeWords_word _ _ _ 2 i hi (by decide)
  refine ⟨out, obs, replay, ?_, by rw [replay.event_count]; decide +kernel,
    ⟨?_, emit_status call.cpu call.live call.returnCanonical apart, memory, returns, stack, live, regs, xmm, fs, gs, mmx, mxcsr, ?_⟩, footprint⟩
  · have sameStart : {call.cpu with mem := call.cpu.mem} = call.cpu := by cases call.cpu; rfl
    rw [sameStart] at scheduled
    exact scheduled
  · apply emit_tag_matches
    apply tag_reference (byteView call.cpu.mem) (byteView out.mem) (emitImage.source call.cpu) p _ _ call.reduced
    · simpa only [Nat.mul_zero, BitVec.ofNat_eq_ofNat, BitVec.add_zero, tagDigit, if_pos rfl] using readback 0 (by decide)
    · simpa only [Nat.mul_one, BitVec.ofNat_eq_ofNat, tagDigit, if_neg (by decide : ¬1 = 0)] using readback 1 (by decide)
  · intro a held outside
    have exterior := caller_outside_delta _ call.tagExtent a outside
    have before := writeWords_outside (byteView call.cpu.mem) p (tagDigit words) 2 a exterior
    change (emitMemory call.cpu).cells a = (byteView call.cpu.mem).cells a at before
    rw [← memory] at before
    have octets := read8_of_cell a before
    simp only [byteView_read] at octets
    exact (same a held).trans octets

def emitSpecification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := EmitInvocation
  Environment := EmitInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} call => emitScope base call.cpu
  accesses := fun e => [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := EmitResult
  stepBound := fun _ => 17
  scheduled := fun {base} call env obs out => ScheduledExecution emitInstructions base call.authority env 0 call.cpu obs out
  costed := fun {base} call env _ obs out cost =>
    ScheduledExecution emitInstructions base call.authority env 0 call.cpu obs out ∧ cost = obs.length
  samePublic a b := SameLeafAddresses emitImage a.cpu b.cpu ∧
    a.cpu.mem.readSize .q (linkPtr a.cpu) = b.cpu.mem.readSize .q (linkPtr b.cpu)

namespace poly1305_emit

def requirements : Stateless.Requirements := emitSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine emitSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_emit call env
    exact ⟨out, events, native, bound, result, fun e he access ha =>
      (List.mem_singleton.mp ha).symm ▸ allowed e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_emit a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_emit b envB
    rw [← emit_public_trace serialA serialB same.1] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

end poly1305_emit
end Crypto.Poly1305.X86_64
