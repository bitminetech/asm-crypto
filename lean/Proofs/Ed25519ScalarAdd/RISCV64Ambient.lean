import Proofs.Ed25519ScalarAdd.RISCVEqual
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.Ed25519ScalarAdd.RISCVAccess
import Proofs.ModularAdd.RISCVSail
import Proofs.RISCV64.Generated.SailEd25519ScalarAddDecode
import Reference.Ed25519ScalarAdd
import Reference.ModularAdd
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Ed25519.ScalarAdd.RISCV64.Standard

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read8 restricted_read restricted_write restricted_exec restricted_scope)

open Crypto.P256.ModAdd Crypto.P256.ModAdd.RISCV64

open Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.P256.ModAdd.RISCV64.Linked (CheckedSailImage SailRun)
local notation "Loaded" => Crypto.P256.ModAdd.RISCV64.Linked.Loaded instructions
local notation "Scheduled" => Crypto.P256.ModAdd.RISCV64.Linked.Scheduled instructions
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : CPU) : Region := ⟨s.reg 13#5, 32⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def modulusRegion (size : Nat) (s : CPU) : Region := ⟨s.reg 12#5, size⟩
def codeRegion (base : Addr) : Region := ⟨base, byteLength instructions + 2⟩

def scopeAt (size : Nat) (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (leftRegion s).Contains p ∨
    (rightRegion s).Contains p ∨ (modulusRegion size s).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (modulusBytes : Nat) (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 13#5).toNat % 8 = 0
  leftAligned : (cpu.reg 10#5).toNat % 8 = 0
  rightAligned : (cpu.reg 11#5).toNat % 8 = 0
  modulusAligned : (cpu.reg 12#5).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  resultValid : (resultRegion cpu).Valid
  separateLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  separateRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion modulusBytes cpu)
  modulusEnough : 32 ≤ modulusBytes
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion modulusBytes cpu) cpu.mem
  executable : cpu.mem.canExec base (byteLength instructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  leftBound : (readLimbs cpu.mem (cpu.reg 10#5)).value < (readLimbs cpu.mem (cpu.reg 12#5)).value
  rightBound : (readLimbs cpu.mem (cpu.reg 11#5)).value < (readLimbs cpu.mem (cpu.reg 12#5)).value

noncomputable def clipped {n : Nat} {base : Addr} (c : Invocation n base) :
    Crypto.Ed25519.ScalarAdd.RISCV64.Invocation n base := by
  let sc := scopeAt n base c.cpu
  have eqScope : scopeAt n base (view sc c.cpu) = sc := by
    simp [sc, scopeAt, codeRegion, resultRegion, leftRegion, rightRegion, modulusRegion]
  refine { cpu := view sc c.cpu
           pc := by simpa using c.pc
           code := ?_
           baseAligned := c.baseAligned
           stackAligned := by simpa using c.stackAligned
           returnAligned := by simpa using c.returnAligned
           resultAligned := by simpa [resultRegion] using c.resultAligned
           leftAligned := by simpa [leftRegion] using c.leftAligned
           rightAligned := by simpa [rightRegion] using c.rightAligned
           modulusAligned := by simpa [modulusRegion] using c.modulusAligned
           codeValid := c.codeValid
           resultValid := by simpa [resultRegion] using c.resultValid
           separateLeft := by simpa [resultRegion, leftRegion] using c.separateLeft
           separateRight := by simpa [resultRegion, rightRegion] using c.separateRight
           separateCode := by simpa [resultRegion] using c.separateCode
           separateModulus := by simpa [resultRegion, modulusRegion] using c.separateModulus
           modulusEnough := c.modulusEnough
           executable := ?_, writable := ?_, left := ?_, right := ?_, modulus := ?_, permissions := ?_,
           leftBound := ?_, rightBound := ?_ }
  · intro i hi
    have old := c.code i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact old
  · refine ⟨by simpa [leftRegion] using c.left.extent, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inl hp))))]
    exact c.left.read p hp
  · refine ⟨by simpa [rightRegion] using c.right.extent, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inr (Or.inl hp)))))]
    exact c.right.read p hp
  · refine ⟨by simpa [modulusRegion] using c.modulus.extent, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inr (Or.inr hp)))))]
    exact c.modulus.read p hp
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact Or.inl (Or.inl (caller_region_contains_offset _ c.codeValid _ hi)))]
    exact c.executable
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from hp))]
    exact c.writable p hp
  · change ScopedPermissions (scopeAt n base (view sc c.cpu)) (view sc c.cpu).mem
    rw [eqScope, view_mem]
    exact restricted_scope sc c.cpu.mem
  · simpa [view_mem, readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using c.leftBound
  · simpa [view_mem, readLimbs, Crypto.BlsFp6Mul.RISCV64.restricted_read64] using c.rightBound

structure Invocation.Environment {n : Nat} {base : Addr} (call : Invocation n base) where
  schedule : MemorySchedule (scopeAt n base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (scopeAt n base call.cpu) (event tick state)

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

private theorem code_held {size : Nat} {base : Addr} (c : Invocation size base) (j : Nat) (hi : j < byteLength instructions + 2) :
    (scopeAt size base c.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid _ hi))

private theorem result_held {size : Nat} {base : Addr} (c : Invocation size base) (i : Fin 4) (j : Fin 8) :
    (scopeAt size base c.cpu).protected (c.cpu.reg 13#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultValid
  change 8 * i.val + j.val < 32
  have := i.isLt
  have := j.isLt
  omega

private def clobbers : List Reg := [5, 6, 7, 10, 11, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxRecDepth 8192 in
private theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (execute code s).reg r = s.reg r := by
  have checked : code.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

private def encodeLimbs (w : Words) : NumberBytes := toLE 32 w.value

private theorem encoded_value (w : Words) : ofLE (encodeLimbs w) = w.value := by
  rw [encodeLimbs, EthLib.Base.ByteOrder.ofLE_toLE]
  exact Nat.mod_eq_of_lt w.value_lt

private def expected (s : CPU) : NumberBytes := referenceBytes (encodeLimbs (readLimbs s.mem (s.reg 10#5)))
  (encodeLimbs (readLimbs s.mem (s.reg 11#5))) (encodeLimbs (readLimbs s.mem (s.reg 12#5)))

structure Result {size : Nat} {base : Addr} (c : Invocation size base) (out : CPU) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (c.cpu.reg 13#5)) = expected c.cpu
  returnCode : out.reg 10#5 = 0
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ clobbers, out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt size base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem result_from_agreement {size : Nat} {base : Addr} (c : Invocation size base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt size base c.cpu).protected final out)
    (memory : final.mem = writeLimbs c.cpu.mem (c.cpu.reg 13#5)
      (selectLimbs (readLimbs c.cpu.mem (c.cpu.reg 10#5)) (readLimbs c.cpu.mem (c.cpu.reg 11#5))
        (readLimbs c.cpu.mem (c.cpu.reg 12#5))))
    (status : final.reg 10#5 = 0)
    (ret : final.pc = c.cpu.reg 1#5 &&& 18446744073709551614#64)
    (regs : ∀ r ∉ clobbers, final.reg r = c.cpu.reg r) : Result c out := by
  let answer := selectLimbs (readLimbs c.cpu.mem (c.cpu.reg 10#5)) (readLimbs c.cpu.mem (c.cpu.reg 11#5))
    (readLimbs c.cpu.mem (c.cpu.reg 12#5))
  have word (i : Fin 4) : out.mem.read64 (c.cpu.reg 13#5 + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (result_held c i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have result : readLimbs out.mem (c.cpu.reg 13#5) = answer := by
    have a := word 0
    have b := word 1
    have d := word 2
    have e := word 3
    generalize answer = value at a b d e ⊢
    cases value
    simp [readLimbs, wordAt] at a b d e ⊢
    exact ⟨a, b, d, e⟩
  refine ⟨?_, ?_, agreement.pc.symm.trans (ret.trans (aligned_link _ c.returnAligned)), ?_, ?_⟩
  · rw [result, expected, referenceBytes]
    simp only [encoded_value]
    exact congrArg (toLE 32) (selectLimbs_value _ _ _ c.leftBound c.rightBound)
  · exact (by simp only [CPU.reg, agreement.registers] : out.reg 10#5 = final.reg 10#5).trans status
  · intro r independent
    exact (by simp only [CPU.reg, agreement.registers] : out.reg r = final.reg r).trans (regs r independent)
  · intro p held outside
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, writeLimbs]
    apply writeWords_outside
    exact caller_outside_delta _ c.resultValid p outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 10000000 in
private theorem linked_image_checked :
    Crypto.P256.ModAdd.RISCV64.Linked.checkFragment instructions 0 code = true := by decide +kernel

set_option maxRecDepth 16384 in
set_option maxHeartbeats 8000000 in
private theorem sail_image : CheckedSailImage instructions := by
  refine ⟨by decide +kernel, ?_⟩
  intro machine profile offset fits
  apply ed25519scalaraddDecodeAtStarts machine profile offset
  rw [← Option.some.inj ed25519scalaraddDecodeStartsComplete]
  exact List.mem_range.mpr fits

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem scheduled {size : Nat} {base : Addr} (c : Invocation size base) (env : c.Environment) :
    ∃ out, Scheduled base env.schedule 0 c.cpu (observations code c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observations code c.cpu, ∀ a ∈ e, CallAccess (scopeAt size base c.cpu) (memoryEvent a) := by
  have exec : c.cpu.mem.canExec base (byteLength instructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants instructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : CallGrants c.cpu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.left c.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant c.right c.rightAligned off aligned fits
    · intro off aligned fits
      exact read_grant c.modulus c.modulusAligned off aligned (Nat.le_trans fits c.modulusEnough)
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits
  have machine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := instructions) (ops := code) linked_image_checked (by simpa using c.pc) c.code entry (call_grants grants)
  let small := clipped c
  have smallExec : small.cpu.mem.canExec base (byteLength instructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp small.executable i (by omega))
  have smallEntry : CodeGrants instructions base small.cpu := ⟨small.baseAligned, smallExec⟩
  have smallGrants : CallGrants small.cpu := by
    have convert (r : Region) (h : Crypto.Ed25519.ScalarAdd.RISCV64.Readable r small.cpu.mem) :
        Readable r small.cpu.mem := ⟨h.extent, h.read⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant (convert _ small.left) small.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant (convert _ small.right) small.rightAligned off aligned fits
    · intro off aligned fits
      exact read_grant (convert _ small.modulus) small.modulusAligned off aligned (Nat.le_trans fits small.modulusEnough)
    · intro off aligned fits; exact write_grant small.resultValid small.writable small.resultAligned off aligned fits
  have smallMachine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := instructions) (ops := code) linked_image_checked (by simpa using small.pc) small.code smallEntry (call_grants smallGrants)
  have same : SameAddresses small.cpu c.cpu := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have trace := public_trace same
  have held := smallMachine.borrowed_accesses small.permissions
  have allowed : ∀ e ∈ observations code c.cpu, ∀ a ∈ e, CallAccess (scopeAt size base c.cpu) (memoryEvent a) := by
    rw [← trace]
    simpa [small, clipped, scopeAt, codeRegion, resultRegion, leftRegion, rightRegion, modulusRegion] using held
  obtain ⟨out, run, agree⟩ := machine.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e member a hit => within_scope (allowed e member a hit)) (fun i hi => code_held c i (by omega))
  obtain ⟨memory, ret, _, status⟩ := serial_effect c.cpu
  exact ⟨out, run, result_from_agreement c agree memory status ret (preserves_registers c.cpu), allowed⟩

def specification (size : Nat) : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation size
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt size base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 66
  scheduled := fun {base} c env events out => Scheduled base env.schedule 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled base env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SameAddresses a.cpu b.cpu

private theorem recorded_accesses {size : Nat} {base : Addr} (c : Invocation size base) {events : List (List Access)}
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt size base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt size base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact allowed e he a member

set_option maxRecDepth 8192 in
private theorem complete (size : Nat) : (specification size).Complete := by
  intro base c env
  obtain ⟨out, path, result, allowed⟩ := scheduled c env
  refine ⟨out, observations code c.cpu, path, ?_, result, recorded_accesses c allowed⟩
  change (observations code c.cpu).length ≤ 66
  rw [observations_length]
  decide +kernel

private theorem timing (size : Nat) : OwnedTiming (specification size) := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := scheduled a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := scheduled b envB
  have agree := public_trace same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observations code a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded_accesses a allowedA, recorded_accesses b allowedB⟩

structure SailEnvironment {size : Nat} {base : Addr} (c : Invocation size base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  window : RAMWindow base (byteLength instructions + 2)
  ram : ∀ p, (scopeAt size base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.placement {size : Nat} {base : Addr} {c : Invocation size base}
    (env : SailEnvironment c) : ScheduledCode env.legacy.schedule instructions base c.cpu := by
  refine ⟨c.code, ⟨env.window, c.executable, sail_image.packed⟩, fun i hi => code_held c i (by omega), ?_⟩
  intro tick cpu allowed
  have cells (j : Nat) (hj : j < byteLength instructions + 2) :=
    env.legacy.schedule.preserves tick cpu _ (code_held c j hj)
  exact (Crypto.ARM64.Imported.canExec_cells_eq _ _ _ _ cells).symm.trans allowed

def sailTransfer (size : Nat) : PlacedSailTransfer (specification size) where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    SailRun env.legacy.schedule 0 env.machine call.cpu events actual out ∧
      StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path owned
    exact path.to_sail sail_image env.placement env.ram
      (fun e he a ha => owned e he (memoryEvent a) (List.mem_map_of_mem ha)) env.board env.initial

theorem equal_for (size : Nat) : Stateless.Equal (sailTransfer size).specification.requirements :=
  (sailTransfer size).equal (complete size) (timing size) (fun _ => ()) (fun h => h.1)

end Crypto.Ed25519.ScalarAdd.RISCV64.Standard

namespace Crypto.Ed25519.ScalarAdd.RISCV64.ed25519_scalar_add

def requirements := (Crypto.Ed25519.ScalarAdd.RISCV64.Standard.sailTransfer 136).specification.requirements
theorem equal : Crypto.Baseline.Stateless.Equal requirements := Crypto.Ed25519.ScalarAdd.RISCV64.Standard.equal_for 136

end Crypto.Ed25519.ScalarAdd.RISCV64.ed25519_scalar_add
