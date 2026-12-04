import Proofs.AES128CTR.ARM64BitsliceTrace
import Proofs.AES128CTR.ARM64Literals
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.BitsliceReference
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells writeWords_outside writeWords_word)

def bitsliceRegion (s : Arm64.State) : Region := ⟨bitsliceBuffer s, 64⟩
def bitsliceCodeRegion (base : Address) (routine : CtrRoutine) : Region :=
  ⟨routine.address base, 4 * routine.bytes.length⟩
def bitsliceLiteralRegion (base : Address) : Region := ⟨literalAddress base, literals.size⟩

def bitsliceScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (∃ routine, (bitsliceCodeRegion base routine).Contains p) ∨ (bitsliceLiteralRegion base).Contains p
  exclusive p := (bitsliceRegion s).Contains p

structure BitsliceInvocation (base : Address) where
  cpu : Arm64.State
  pc : cpu.pc = CtrRoutine.bitslice.address base
  live : cpu.status = .Running
  code : CtrCodeLoaded base cpu.mem
  literals : CtrLiteralsLoaded base cpu.mem
  extent : (bitsliceRegion cpu).Valid
  codeExtent : ∀ routine, (bitsliceCodeRegion base routine).Valid
  literalExtent : (bitsliceLiteralRegion base).Valid
  bufferAligned : (bitsliceBuffer cpu).toNat % 8 = 0
  stackAligned : cpu.spAligned = true
  returnAligned : (cpu.readReg64 .lr).toNat % 4 = 0
  separateCode : ∀ routine, (bitsliceRegion cpu).Disjoint (bitsliceCodeRegion base routine)
  separateLiterals : (bitsliceRegion cpu).Disjoint (bitsliceLiteralRegion base)
  readable : ∀ p, (bitsliceRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (bitsliceRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (bitsliceScope base cpu) cpu.mem

def BitsliceInvocation.Environment {base : Address} (c : BitsliceInvocation base) :=
  BorrowEnvironment (bitsliceScope base c.cpu) (fun _ => True)

private theorem BitsliceInvocation.reads {base : Address} (c : BitsliceInvocation base) : BitsliceReads c.cpu :=
  loaded_bitslice_reads base c.cpu c.literals c.pc (fun i =>
    caller_region_read _ _ c.extent c.readable (8 * i.val) 8 (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega))

private theorem BitsliceInvocation.writes {base : Address} (c : BitsliceInvocation base) :
    ∀ i : Fin 8, c.cpu.mem.canWrite (bitsliceBuffer c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_write _ _ c.extent c.writable (8 * i.val) 8 (by
    change 8 * i.val + 8 ≤ 64
    have := i.isLt
    omega)

def bitsliceWords (s : Arm64.State) (addr : Address) : Words :=
  fun i => s.mem.read64 (addr + BitVec.ofNat 64 (8 * i.val))

structure BitsliceResult {base : Address} (c : BitsliceInvocation base) (out : Arm64.State) : Prop where
  output : bitsliceWords out (bitsliceBuffer c.cpu) =
    Crypto.Reference.aes128Bitslice (c.cpu.readReg64 .x1 != 0#64) (bitsliceWords c.cpu (bitsliceBuffer c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  abi : ModeledCPUABI c.cpu out
  outside : ∀ p, (bitsliceScope base c.cpu).protected p → ¬(bitsliceRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] executeBitslice bitsliceEvents

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
private theorem scheduled_bitslice {base : Address} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (bitsliceEvents c.cpu) out ∧ BitsliceResult c out ∧
      ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (observedAccessEvent e) := by
  have replay := bitslice_native_observed base c.cpu c.reads c.writes c.pc c.live c.code
  have effect := bitslice_effect c.cpu c.reads c.writes
  have frame := bitslice_register_frame c.cpu
  dsimp only at effect
  generalize executeBitslice c.cpu = serial at replay effect frame
  obtain ⟨out, schedule, projection, memory⟩ :=
    replay.scheduled env c.permissions 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨written, returns, stack, running⟩ := effect
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projection).symm
  refine ⟨out, schedule, ⟨?_, (congrArg Arm64.State.pc projection).symm.trans returns,
    (congrArg Arm64.State.status projection).symm.trans (running.trans c.live), ?_, ?_⟩,
    replay.borrowed_accesses c.permissions⟩
  · funext i
    have inside (j : Fin 8) : 8 * i.val + j.val < (bitsliceRegion c.cpu).bytes := by
      change 8 * i.val + j.val < 64
      have := i.isLt
      have := j.isLt
      omega
    have same : bitsliceWords out (bitsliceBuffer c.cpu) i = bitsliceWords serial (bitsliceBuffer c.cpu) i := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (memory _ (.inr (caller_region_contains_offset _ c.extent _ (inside j)))).symm
    rw [same]
    unfold bitsliceWords
    rw [written, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    have idx : Fin.ofNat 8 i.val = i := Fin.ext (Nat.mod_eq_of_lt i.isLt)
    rw [idx]
    exact congrFun (bitslice_mode_reference (bitsliceWords c.cpu (bitsliceBuffer c.cpu))
      (c.cpu.readReg64 .x1)) i
  · refine ⟨?_, (congrArg Arm64.State.sp projection).symm.trans stack,
      (congrArg Arm64.State.vregs projection).symm.trans frame.vectors,
      (congrArg Arm64.State.fpsr projection).symm.trans frame.fpsr,
      (congrArg Arm64.State.tpidrEl0 projection).symm.trans frame.threadPointer⟩
    funext i
    unfold nonvolatile
    exact (reg _).trans (frame.regs _ (by
      simp [nativeSaved, BitVec.toNat_ofNat]
      omega))
  · intro p held outside
    exact (memory p held).symm.trans (by
      rw [written]
      exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.extent p outside))

def bitsliceSpecification : BorrowedNative where
  State := Arm64.State
  Event := InstructionObservation
  Call := BitsliceInvocation
  Environment := BitsliceInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} c => bitsliceScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.accesses tick state trivial
  result := BitsliceResult
  stepBound := fun _ => 158
  scheduled := fun {base} c env events out => CtrSchedule base env 0 c.cpu events out
  costed := fun {base} c env profile events out cost => CtrCostedRun base profile env 0 c.cpu events out cost
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu

namespace aes128_bitslice

def requirements : Stateless.Requirements := bitsliceSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine bitsliceSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, result, allowed⟩ := scheduled_bitslice call env
    exact ⟨out, _, ran, (bitslice_event_count call.cpu).le, result,
      fun e present access picked => (List.mem_singleton.mp picked).symm ▸ allowed e present⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := scheduled_bitslice a envA
    obtain ⟨outB, runB, _, _⟩ := scheduled_bitslice b envB
    rw [← bitslice_public_trace same a.pc a.reads b.reads a.writes b.writes a.live b.live a.code b.code] at runB
    exact ⟨outA, outB, _, _, runA.costed profile, runB.costed profile⟩
  · intro base call env profile events out cost run
    exact run.erase

#print axioms equal

end aes128_bitslice
end Crypto.AES128CTR.ARM64
