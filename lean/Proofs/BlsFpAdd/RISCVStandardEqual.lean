import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BlsFpAdd.RISCVStandardEntryPath
import Proofs.BlsFpAdd.EthLibAdapter
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFpAdd.RISCV64.Standard


open Crypto.Baseline
open Crypto.BlsFpNeg (Words modulusWords)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (writeWords nthWord)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
local notation "Loaded" => Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpAdd.StandardImage.riscvInstructions
local notation "Scheduled" => Crypto.P256.ModAdd.RISCV64.Linked.Scheduled Crypto.BlsFpAdd.StandardImage.riscvInstructions

def entryConstantAddr (base : Addr) : Addr := base + BitVec.ofNat 64 Crypto.BlsFpAdd.StandardImage.riscvModulusOffset

def resultRegion (s : CPU) : Region := ⟨s.reg 12#5, 48⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def modulusRegion (base : Addr) : Region := ⟨entryConstantAddr base, 48⟩
def codeRegion (base : Addr) : Region := ⟨base, byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨
    ((leftRegion s).Contains p ∨ (rightRegion s).Contains p) ∧ ¬(resultRegion s).Contains p ∨
    (modulusRegion base).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 12#5).toNat % 8 = 0
  leftAligned : (cpu.reg 10#5).toNat % 8 = 0
  rightAligned : (cpu.reg 11#5).toNat % 8 = 0
  modulusAligned : (entryConstantAddr base).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  resultValid : (resultRegion cpu).Valid
  separateLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  separateRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (entryConstantAddr base) = modulusWords
  executable : cpu.mem.canExec base (byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  leftBound : (readLimbs cpu.mem (cpu.reg 10#5)).value < Crypto.BlsFpNeg.modulus
  rightBound : (readLimbs cpu.mem (cpu.reg 11#5)).value < Crypto.BlsFpNeg.modulus

structure Invocation (base : Addr) extends Call base where
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scopeAt base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base call.cpu) (event tick state)

private theorem read_grant {m : Crypto.RISCV64.Memory} {r : Region} (reading : Readable r m)
    (aligned : r.base.toNat % 8 = 0) (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.read (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_read _ _ reading.extent reading.read off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem write_grant {m : Crypto.RISCV64.Memory} {r : Region} (valid : r.Valid)
    (writing : ∀ p, r.Contains p → m.canWrite p 1 = true) (aligned : r.base.toNat % 8 = 0)
    (off : Nat) (offsetAligned : off % 8 = 0) (fits : off + 8 ≤ r.bytes) :
    (Access.write (r.base + BitVec.ofNat 64 off) .double).permitted m = true := by
  simp only [Access.permitted, Width.bytes, Bool.and_eq_true, beq_iff_eq]
  refine ⟨?_, caller_region_write _ _ valid writing off 8 fits⟩
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]
  omega

private theorem code_held {base : Addr} (c : Call base) (j : Nat) (hi : j < byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2) :
    (scopeAt base c.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid _ hi))

private theorem result_held {base : Addr} (c : Call base) (i : Fin 6) (j : Fin 8) :
    (scopeAt base c.cpu).protected (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultValid
  change 8 * i.val + j.val < 48
  have := i.isLt
  have := j.isLt
  omega

private def clobbers : List Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxRecDepth 8192 in
private theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (Crypto.P256.ModAdd.RISCV64.execute fullCode s).reg r = s.reg r := by
  have checked : fullCode.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

private def expected (s : CPU) : Nat := ethlibReference (readLimbs s.mem (s.reg 10#5)).bytes
  (readLimbs s.mem (s.reg 11#5)).bytes

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  fieldValue : (readLimbs out.mem (c.cpu.reg 12#5)).value = expected c.cpu
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ clobbers, out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem read_result_words {base : Addr} (c : Call base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (answer : Words) (memory : final.mem = writeWords c.cpu.mem (c.cpu.reg 12#5) answer) :
    readLimbs out.mem (c.cpu.reg 12#5) = answer := by
  have word (i : Fin 6) : out.mem.read64 (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (result_held c i j)).symm),
      memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

attribute [local irreducible] addResidues in
private theorem result_from_agreement {base : Addr} (c : Call base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (memory : final.mem = writeWords c.cpu.mem (c.cpu.reg 12#5)
      (addResidues (readLimbs c.cpu.mem (c.cpu.reg 10#5)) (readLimbs c.cpu.mem (c.cpu.reg 11#5))))
    (status : final.reg 10#5 = 0#64)
    (ret : final.pc = c.cpu.reg 1#5 &&& 18446744073709551614#64)
    (regs : ∀ r ∉ clobbers, final.reg r = c.cpu.reg r) : Result c out := by
  have result := read_result_words c agreement _ memory
  refine ⟨?_, ?_, agreement.pc.symm.trans (ret.trans (aligned_link _ c.returnAligned)), ?_, ?_⟩
  · exact (congrArg Words.value result).trans (residues_ethlib _ _ c.leftBound c.rightBound)
  · exact (by simp only [CPU.reg, agreement.registers] : out.reg 10#5 = final.reg 10#5).trans status
  · intro r independent
    exact (by simp only [CPU.reg, agreement.registers] : out.reg r = final.reg r).trans (regs r independent)
  · intro p held outside
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, writeWords]
    apply writeWords_outside
    exact caller_outside_delta _ c.resultValid p outside

private theorem native_path {base : Addr} (c : Call base) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpAdd.StandardImage.riscvInstructions base
      c.cpu (observations fullCode c.cpu) (Crypto.P256.ModAdd.RISCV64.execute fullCode c.cpu) := by
  have exec : c.cpu.mem.canExec base (byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants Crypto.BlsFpAdd.StandardImage.riscvInstructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : EntryGrants c.cpu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.left c.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant c.right c.rightAligned off aligned fits
    · intro off aligned fits
      rw [c.pc]
      exact read_grant c.modulus c.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits
  exact Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := Crypto.BlsFpAdd.StandardImage.riscvInstructions) (ops := fullCode) checked_image (by simpa using c.pc) c.code entry (entry_grants grants)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
private theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, Scheduled base env.schedule 0 c.cpu (observations fullCode c.cpu) out ∧ Result c.toCall out ∧
      ∀ e ∈ observations fullCode c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  have machine := native_path c.toCall
  have allowed := machine.borrowed_accesses c.permissions
  obtain ⟨out, run, agree⟩ := machine.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e member a hit => within_scope (allowed e member a hit)) (fun i hi => code_held c.toCall i (by omega))
  have constants : readLimbs c.cpu.mem (entryConstantAddr c.cpu.pc) = modulusWords := by
    rw [c.pc]
    exact c.constantsMatch
  obtain ⟨memory, ret, _, status⟩ := entry_serial c.cpu constants c.leftBound c.rightBound
  exact ⟨out, run, result_from_agreement c.toCall agree memory status ret (preserves_registers c.cpu), allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result c := Result c.toCall
  stepBound := fun _ => fullCode.length
  scheduled := fun {base} c env events out => Scheduled base env.schedule 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled base env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := EntryPublic a.cpu b.cpu

private theorem recorded_accesses {base : Addr} (c : Call base) {events : List (List Access)}
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact allowed e he a member

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, allowed⟩ := scheduled c env
  refine ⟨out, observations fullCode c.cpu, path, ?_, result, recorded_accesses c.toCall allowed⟩
  change (observations fullCode c.cpu).length ≤ fullCode.length
  rw [observations_length]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := scheduled a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := scheduled b envB
  have agree := entry_public same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observations fullCode a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded_accesses a.toCall allowedA, recorded_accesses b.toCall allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  window : RAMWindow base (byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2)
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.placement {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) : ScheduledCode env.legacy.schedule Crypto.BlsFpAdd.StandardImage.riscvInstructions base c.cpu := by
  refine ⟨c.code, ⟨env.window, c.executable, sail_image.packed⟩, fun i hi => code_held c.toCall i (by omega), ?_⟩
  intro tick cpu allowed
  have cells (j : Nat) (hj : j < byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2) :=
    env.legacy.schedule.preserves tick cpu _ (code_held c.toCall j hj)
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).symm.trans allowed

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail sail_image env.placement env.ram
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

theorem equal_for : Stateless.Equal sailTransfer.specification.requirements :=
  sailTransfer.equal complete timing (fun _ => ()) (fun h => h.1)


namespace Ambient

open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read8 restricted_read64 restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)

set_option maxRecDepth 12000
set_option maxHeartbeats 12000000

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := scopeAt base c.cpu
  refine {
    cpu := view sc c.cpu,
    pc := c.pc,
    code := ?_,
    baseAligned := c.baseAligned,
    stackAligned := c.stackAligned,
    returnAligned := c.returnAligned,
    resultAligned := c.resultAligned,
    leftAligned := c.leftAligned,
    rightAligned := c.rightAligned,
    modulusAligned := c.modulusAligned,
    codeValid := c.codeValid,
    resultValid := c.resultValid,
    separateLeft := c.separateLeft,
    separateRight := c.separateRight,
    separateCode := c.separateCode,
    separateModulus := c.separateModulus,
    left := ⟨c.left.extent, ?_⟩,
    right := ⟨c.right.extent, ?_⟩,
    modulus := ⟨c.modulus.extent, ?_⟩,
    constantsMatch := ?_,
    executable := ?_,
    writable := ?_,
    leftBound := ?_,
    rightBound := ?_,
    permissions := ?_ }

  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.code i hi
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl ⟨.inl hp, fun hit => c.separateLeft p ⟨hit, hp⟩⟩))) (c.left.read p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inl ⟨.inr hp, fun hit => c.separateRight p ⟨hit, hp⟩⟩))) (c.right.read p hp)
  · intro p hp
    rw [view_mem]
    exact restrict_byte_read (.inl (.inr (.inr hp))) (c.modulus.read p hp)
  · simpa only [view_mem, readLimbs, restricted_read64] using c.constantsMatch
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (fun j hi => code_held c j hi)]
    exact c.executable
  · intro p hp
    rw [view_mem]
    exact restrict_byte_write hp (c.writable p hp)
  · simpa only [view_mem, readLimbs, restricted_read64] using c.leftBound
  · simpa only [view_mem, readLimbs, restricted_read64] using c.rightBound
  · rw [view_mem]
    exact restricted_scope sc c.cpu.mem

structure Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (scopeAt base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt base c.cpu) (event tick state)

private theorem scheduled {base : Addr} (c : Call base) (env : Environment c) :
    ∃ out, Scheduled base env.schedule 0 c.cpu (observations fullCode c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observations fullCode c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  have machine := native_path c
  let small := clipped c
  have trace := (entry_public (show EntryPublic small.cpu c.cpu from ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩))
  have allowed := (native_path small.toCall).borrowed_accesses small.permissions
  rw [trace] at allowed
  obtain ⟨out, run, agree⟩ := machine.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e member a hit => within_scope (allowed e member a hit)) (fun i hi => code_held c i (by omega))
  have constants : readLimbs c.cpu.mem (entryConstantAddr c.cpu.pc) = modulusWords := by
    rw [c.pc]
    exact c.constantsMatch
  obtain ⟨memory, ret, _, status⟩ := entry_serial c.cpu constants c.leftBound c.rightBound
  exact ⟨out, run, result_from_agreement c agree memory status ret (preserves_registers c.cpu), allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Call
  Environment := Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => fullCode.length
  scheduled := fun {base} c env events out => Scheduled base env.schedule 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled base env.schedule 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := EntryPublic a.cpu b.cpu

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, allowed⟩ := scheduled c env
  refine ⟨out, observations fullCode c.cpu, path, ?_, result, recorded_accesses c allowed⟩
  change (observations fullCode c.cpu).length ≤ fullCode.length
  rw [observations_length]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same profile
  obtain ⟨outA, pathA, _, allowedA⟩ := scheduled a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := scheduled b envB
  have agree := entry_public same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observations fullCode a.cpu, ((observations fullCode a.cpu).map profile).sum, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded_accesses a allowedA, recorded_accesses b allowedB⟩

structure SailEnvironment {base : Addr} (c : Call base) where
  legacy : Environment c
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  window : RAMWindow base (byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2)
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.placement {base : Addr} {c : Call base}
    (env : SailEnvironment c) : ScheduledCode env.legacy.schedule Crypto.BlsFpAdd.StandardImage.riscvInstructions base c.cpu := by
  refine ⟨c.code, ⟨env.window, c.executable, sail_image.packed⟩, fun i hi => code_held c i (by omega), ?_⟩
  intro tick cpu allowed
  have cells (j : Nat) (hj : j < byteLength Crypto.BlsFpAdd.StandardImage.riscvInstructions + 2) :=
    env.legacy.schedule.preserves tick cpu _ (code_held c j hj)
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).symm.trans allowed

def sailTransfer : PlacedSailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail sail_image env.placement env.ram
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

theorem equal_for : Stateless.Equal sailTransfer.specification.requirements :=
  sailTransfer.equal complete timing (fun _ _ => 1) (fun h => h.1)


namespace bls_fp_add_standard

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements := equal_for

#print axioms equal
end bls_fp_add_standard
end Ambient

end Crypto.BlsFpAdd.RISCV64.Standard


namespace Crypto.BlsFpAdd.RISCV64.Standard.bls_fp_add_standard

def requirements := sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := equal_for

end Crypto.BlsFpAdd.RISCV64.Standard.bls_fp_add_standard

#print axioms Crypto.BlsFpAdd.RISCV64.Standard.bls_fp_add_standard.equal
