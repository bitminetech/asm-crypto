import Proofs.BlsFpAdd.RISCVStandardEqual
import Proofs.BlsFp12Mul.ARMBorrowView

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
