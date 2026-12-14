import Proofs.AES128CTR.ARM64BitsliceTrace
import Proofs.AES128CTR.ARM64Literals
import Proofs.AES128CTR.ARM64Timing
import Proofs.AES128CTR.BitsliceReference
import Proofs.BlsFp12Mul.ARMBorrowView
import Models.ARM64CallFrame
import Proofs.ARM64.ImportedABI
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside writeWords_word)
open Crypto.BlsFp12Mul.ARM64 (view view_scoped code_view restrict_byte_read restrict_byte_write)
open Crypto.BlsFp6Mul.RISCV64 (restricted_read64)

def bitsliceRegion (s : Arm64.State) : Region := ⟨bitsliceBuffer s, 64⟩
def bitsliceCodeRegion (base : Address) (routine : CtrRoutine) : Region :=
  ⟨routine.address base, 4 * routine.bytes.length⟩
def bitsliceLiteralRegion (base : Address) : Region := ⟨literalAddress base, literals.size⟩

def bitsliceDirectionRegion (s : Arm64.State) : Region := ⟨s.readReg64 .x1, 8⟩

def bitsliceScope (base : Address) (s : Arm64.State) : BorrowScope where
  shared p := (∃ routine : CtrRoutine, (⟨(routine.program base).base, (routine.program base).code.length⟩ : Region).Contains p) ∨
    (⟨(literalProgram base).base, (literalProgram base).code.length⟩ : Region).Contains p ∨ (bitsliceDirectionRegion s).Contains p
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
  directionExtent : (bitsliceDirectionRegion cpu).Valid
  directionAligned : (cpu.readReg64 .x1).toNat % 8 = 0
  directionSeparate : (bitsliceRegion cpu).Disjoint (bitsliceDirectionRegion cpu)
  directionRead : ∀ p, (bitsliceDirectionRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  returnOutside : ¬(bitsliceCodeRegion base .bitslice).Contains (cpu.readReg64 .lr)
  fpcr : BitVec 32

def BitsliceInvocation.Environment {base : Address} (c : BitsliceInvocation base) :=
  BorrowEnvironment (bitsliceScope base c.cpu) (fun _ => True)

private theorem BitsliceInvocation.reads {base : Address} (c : BitsliceInvocation base) : BitsliceReads c.cpu :=
  loaded_bitslice_reads base c.cpu c.literals c.pc (fun i =>
    caller_region_read _ _ c.extent c.readable (8 * i.val) 8 (by
      change 8 * i.val + 8 ≤ 64
      have := i.isLt
      omega))
    (by
      simpa only [bitsliceDirectionRegion, BitVec.add_zero] using
        caller_region_read c.cpu.mem (bitsliceDirectionRegion c.cpu) c.directionExtent c.directionRead 0 8
          (by change 0 + 8 ≤ 8; decide))

private theorem BitsliceInvocation.writes {base : Address} (c : BitsliceInvocation base) :
    ∀ i : Fin 8, c.cpu.mem.canWrite (bitsliceBuffer c.cpu + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  exact caller_region_write _ _ c.extent c.writable (8 * i.val) 8 (by
    change 8 * i.val + 8 ≤ 64
    have := i.isLt
    omega)

def bitsliceWords (s : Arm64.State) (addr : Address) : Words :=
  fun i => s.mem.read64 (addr + BitVec.ofNat 64 (8 * i.val))

private theorem bitslice_owned {base : Address} (c : BitsliceInvocation base) :
    ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (observedAccessEvent e) := by
  let scope := bitsliceScope base c.cpu
  let v := view scope c.cpu
  have code : CtrCodeLoaded base v.mem := by
    intro routine
    apply code_view (c.code routine)
    intro i hi
    let region : Region := ⟨(routine.program base).base, (routine.program base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp (c.code routine)).2.1
    exact .inl (.inl ⟨routine, caller_region_contains_offset region valid i hi⟩)
  have literalsLoaded : CtrLiteralsLoaded base v.mem := by
    apply code_view c.literals
    intro i hi
    let region : Region := ⟨(literalProgram base).base, (literalProgram base).code.length⟩
    have valid : region.Valid := (codeLoaded_iff.mp c.literals).2.1
    exact .inl (.inr (.inl (caller_region_contains_offset region valid i hi)))
  let clipped : BitsliceInvocation base :=
    { c with
      cpu := v
      code := code
      literals := literalsLoaded
      readable := fun p h => restrict_byte_read (.inr h) (c.readable p h)
      writable := fun p h => restrict_byte_write h (c.writable p h)
      directionRead := fun p h => restrict_byte_read (.inl (.inr (.inr h))) (c.directionRead p h) }
  have replay := bitslice_native_observed base v clipped.reads clipped.writes c.pc c.live code
  have footprint := replay.borrowed_accesses (view_scoped scope c.cpu.mem)
  have same := bitslice_public_trace (s := v) (t := c.cpu) ⟨rfl, rfl, fun _ _ => rfl⟩ c.pc
    clipped.reads c.reads (restricted_read64 scope c.cpu.mem _) clipped.writes c.writes c.live c.live code c.code
  rw [same] at footprint
  exact footprint

structure BitsliceResult {base : Address} (c : BitsliceInvocation base) (out : Arm64.State) : Prop where
  output : bitsliceWords out (bitsliceBuffer c.cpu) =
    Crypto.Reference.aes128Bitslice (c.cpu.mem.read64 (c.cpu.readReg64 .x1) != 0#64) (bitsliceWords c.cpu (bitsliceBuffer c.cpu))
  returns : out.pc = c.cpu.readReg64 .lr
  running : out.status = .Running
  stack : out.sp = c.cpu.sp
  registers : RegisterFrame nativeSaved c.cpu out
  status : out.readReg64 .x0 = 0#64
  outside : ∀ p, (bitsliceScope base c.cpu).protected p → ¬(bitsliceRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem bitslice_status_zero (s : Arm64.State) : (executeBitslice s).readReg64 .x0 = 0#64 :=
  bitslice_output_status_zero (bitsliceBody (runDecoded bitsliceInputCode s))

attribute [local irreducible] executeBitslice bitsliceEvents

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem scheduled_bitslice {base : Address} (c : BitsliceInvocation base) (env : c.Environment) :
    ∃ out, CtrSchedule base env 0 c.cpu (bitsliceEvents c.cpu) out ∧ BitsliceResult c out ∧
      ∀ e ∈ bitsliceEvents c.cpu, CallAccess (bitsliceScope base c.cpu) (observedAccessEvent e) := by
  have replay := bitslice_native_observed base c.cpu c.reads c.writes c.pc c.live c.code
  have effect := bitslice_effect c.cpu c.reads c.writes
  have frame := bitslice_register_frame c.cpu
  have owned := bitslice_owned c
  have status := bitslice_status_zero c.cpu
  dsimp only at effect
  generalize executeBitslice c.cpu = serial at replay effect frame status
  obtain ⟨out, schedule, projection, memory⟩ :=
    replay.scheduled_owned env owned 0 c.cpu rfl (fun _ _ => rfl)
  obtain ⟨written, returns, stack, running⟩ := effect
  have reg (r : Arm64.Reg) : out.readReg64 r = serial.readReg64 r := by
    simpa only [projection_read64] using (congrArg (fun s : Arm64.State => s.readReg64 r) projection).symm
  refine ⟨out, schedule, ⟨?_, (congrArg Arm64.State.pc projection).symm.trans returns,
    (congrArg Arm64.State.status projection).symm.trans (running.trans c.live), (congrArg Arm64.State.sp projection).symm.trans stack,
    ?_, (reg _).trans status, ?_⟩, owned⟩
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
      (c.cpu.mem.read64 (c.cpu.readReg64 .x1))) i
  · exact ⟨fun r kept => (reg _).trans (frame.regs r kept),
      (congrArg Arm64.State.vregs projection).symm.trans frame.vectors,
      (congrArg Arm64.State.fpsr projection).symm.trans frame.fpsr,
      (congrArg Arm64.State.tpidrEl0 projection).symm.trans frame.threadPointer⟩
  · intro p held outside
    exact (memory p held).symm.trans (by
      rw [written]
      exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.extent p outside))

inductive BitsliceFramedSchedule (base : BitVec 64) {scope : BorrowScope}
    (env : BorrowEnvironment scope (fun _ => True)) :
    Nat → Crypto.ARM64.CallFrame.State → List InstructionObservation → Crypto.ARM64.CallFrame.State → Prop where
  | nil (tick : Nat) (s : Crypto.ARM64.CallFrame.State) : BitsliceFramedSchedule base env tick s [] s
  | step {tick : Nat} {s out : Crypto.ARM64.CallFrame.State} {op} {routine : CtrRoutine} {rest}
      (allowed : Crypto.Poly1305.ARM64.LinkedOperation op)
      (running : (env.advance tick s.cpu).status = .Running)
      (site : (routine.program base).fetch (env.advance tick s.cpu).pc = some op)
      (fetched : (routine.program base).fetchMem (env.advance tick s.cpu).mem (env.advance tick s.cpu).pc = some op)
      (safe : ¬ DataRace (observedAccessEvent (instructionObservation op (env.advance tick s.cpu))) (env.event tick s.cpu))
      (tail : BitsliceFramedSchedule base env (tick + 1)
        ⟨Crypto.ChaCha20.ARM64.execute op (env.advance tick s.cpu), s.fpcr⟩ rest out) :
      BitsliceFramedSchedule base env tick s (instructionObservation op (env.advance tick s.cpu) :: rest) out

theorem CtrSchedule.bitslice_framed {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (run : CtrSchedule base env tick s obs out) (fpcr : BitVec 32) :
    BitsliceFramedSchedule base env tick ⟨s, fpcr⟩ obs ⟨out, fpcr⟩ := by
  induction run with
  | nil => exact .nil _ _
  | step allowed live site fetched _ safe _ ih => exact .step allowed live site fetched safe ih

theorem BitsliceFramedSchedule.preservesFPCR {base scope} {env : BorrowEnvironment scope (fun _ => True)}
    {tick s obs out} (run : BitsliceFramedSchedule base env tick s obs out) : out.fpcr = s.fpcr := by
  induction run with
  | nil => rfl
  | step _ _ _ _ _ _ ih => exact ih

noncomputable def bitsliceSpecification : BorrowedNative where
  State := Crypto.ARM64.CallFrame.State
  Event := InstructionObservation
  Call := BitsliceInvocation
  Environment := BitsliceInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} c => bitsliceScope base c.cpu
  accesses e := [observedAccessEvent e]
  environmentAccess env tick state := env.event tick state.cpu
  permittedEnvironment env tick state := env.accesses tick state.cpu trivial
  result c out := BitsliceResult c out.cpu ∧ out.fpcr = c.fpcr
  stepBound := fun _ => 160
  scheduled := fun {base} c env events out => CtrSchedule base env 0 c.cpu events out.cpu ∧
    BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ events out
  costed := fun {base} c env profile events out cost => CtrCostedRun base profile env 0 c.cpu events out.cpu cost ∧
    BitsliceFramedSchedule base env 0 ⟨c.cpu, c.fpcr⟩ events out
  samePublic a b := PublicRegisters [0#5, 1#5, 30#5] a.cpu b.cpu ∧
    a.cpu.mem.read64 (a.cpu.readReg64 .x1) = b.cpu.mem.read64 (b.cpu.readReg64 .x1)

namespace aes128_bitslice

noncomputable def requirements : Stateless.Requirements := bitsliceSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine bitsliceSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, result, allowed⟩ := scheduled_bitslice call env
    exact ⟨⟨out, call.fpcr⟩, _, ⟨ran, ran.bitslice_framed call.fpcr⟩, (bitslice_event_count call.cpu).le, ⟨result, rfl⟩,
      fun e present access picked => (List.mem_singleton.mp picked).symm ▸ allowed e present⟩
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _⟩ := scheduled_bitslice a envA
    obtain ⟨outB, runB, _, _⟩ := scheduled_bitslice b envB
    rw [← bitslice_public_trace same.1 a.pc a.reads b.reads same.2 a.writes b.writes a.live b.live a.code b.code] at runB
    exact ⟨⟨outA, a.fpcr⟩, ⟨outB, b.fpcr⟩, _, _,
      ⟨runA.costed profile, runA.bitslice_framed a.fpcr⟩, ⟨runB.costed profile, runB.bitslice_framed b.fpcr⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

#print axioms equal

end aes128_bitslice
end Crypto.AES128CTR.ARM64
