import Reference.KzgFrSubEthLib
import Proofs.BlsFp6Mul.RISCVMemoryView
import Proofs.KzgFrSub.RISCVPath
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.Kzg.FrSub.RISCV64


open Crypto.Baseline Crypto.P256.ModAdd
open Crypto.P256.ModAdd.RISCV64 (readLimbs writeLimbs wordAt)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write allPerm_true_iff)
open Crypto.AES128CTR.RISCV64 (Op observations observations_length run_keeps_register)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions PlacedSailTransfer OwnedTiming within_scope aligned_link)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent Width)
open Crypto.RISCV64.SailPort
open Crypto.BlsFp6Mul.RISCV64
  (restrictMem restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.P256.ModAdd.RISCV64.Linked (SailRun)
local notation "Loaded" => Crypto.P256.ModAdd.RISCV64.Linked.Loaded riscvInstructions
local notation "Scheduled" => Crypto.P256.ModAdd.RISCV64.Linked.Scheduled riscvInstructions
open EthLib.Base.ByteOrder (ofLE toLE)

def resultRegion (s : CPU) : Region := ⟨s.reg 12#5, 32⟩
def leftRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def rightRegion (s : CPU) : Region := ⟨s.reg 11#5, 32⟩
def modulusRegion (base : Addr) : Region := ⟨constantAddr base, 32⟩
def codeRegion (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (leftRegion s).Contains p ∨
    (rightRegion s).Contains p ∨ (modulusRegion base).Contains p
  exclusive p := (resultRegion s).Contains p

structure Readable (r : Region) (m : Crypto.RISCV64.Memory) : Prop where
  extent : r.Valid
  read : ∀ p, r.Contains p → m.canRead p 1 = true

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 12#5).toNat % 8 = 0
  leftAligned : (cpu.reg 10#5).toNat % 8 = 0
  rightAligned : (cpu.reg 11#5).toNat % 8 = 0
  modulusAligned : (constantAddr base).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  resultValid : (resultRegion cpu).Valid
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  left : Readable (leftRegion cpu) cpu.mem
  right : Readable (rightRegion cpu) cpu.mem
  modulus : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (constantAddr base) = modulusWords
  executable : cpu.mem.canExec base (byteLength riscvInstructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  separateLeft : (resultRegion cpu).Disjoint (leftRegion cpu)
  separateRight : (resultRegion cpu).Disjoint (rightRegion cpu)
  returnSuffix : ∀ i : Fin 2, cpu.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
    riscvFetchSuffix[i.val]!.toBitVec
  leftBound : (readLimbs cpu.mem (cpu.reg 10#5)).value < Crypto.Kzg.FrSub.modulus
  rightBound : (readLimbs cpu.mem (cpu.reg 11#5)).value < Crypto.Kzg.FrSub.modulus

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

private theorem code_held {base : Addr} (c : Invocation base) (j : Nat) (hi : j < byteLength riscvInstructions + 2) :
    (scopeAt base c.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid _ hi))

private theorem result_held {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (scopeAt base c.cpu).protected (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultValid
  change 8 * i.val + j.val < 32
  have := i.isLt
  have := j.isLt
  omega

private def clobbers : List Reg := [6, 7, 10, 11, 13, 14, 15, 16, 28, 29, 30]

set_option maxRecDepth 8192 in
private theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (Crypto.P256.ModAdd.RISCV64.execute code s).reg r = s.reg r := by
  have checked : code.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

private def encodeLimbs (w : Words) : NumberBytes := toLE 32 w.value

def expected (s : CPU) : NumberBytes := toLE 32 (reference (encodeLimbs (readLimbs s.mem (s.reg 10#5)))
  (encodeLimbs (readLimbs s.mem (s.reg 11#5))))

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  bytes : encodeLimbs (readLimbs out.mem (c.cpu.reg 12#5)) = expected c.cpu
  decoded : FrInverse.decode (encodeLimbs (readLimbs out.mem (c.cpu.reg 12#5))) =
    FrInverse.decode (encodeLimbs (readLimbs c.cpu.mem (c.cpu.reg 10#5))) -
      FrInverse.decode (encodeLimbs (readLimbs c.cpu.mem (c.cpu.reg 11#5)))
  returns : out.pc = c.cpu.reg 1#5
  status : out.reg 10#5 = 0
  saved : ∀ r ∉ clobbers, out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

theorem Result.returnSuffix {base : Addr} {c : Invocation base} {out : CPU} (r : Result c out)
    (i : Fin 2) : out.mem.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)) =
      riscvFetchSuffix[i.val]!.toBitVec := by
  let p := base + BitVec.ofNat 64 (byteLength riscvInstructions + i.val)
  have within : (codeRegion base).Contains p :=
    caller_region_contains_offset _ c.codeValid _ (by change byteLength riscvInstructions + i.val < byteLength riscvInstructions + 2; have := i.isLt; omega)
  have outside : ¬(resultRegion c.cpu).Contains p := fun h => c.separateCode p ⟨h, within⟩
  exact (Crypto.ARM64.Imported.read8_of_cell _ (r.frame p (.inl (.inl within)) outside)).trans (c.returnSuffix i)

private theorem read_result_words {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (answer : Words) (memory : final.mem = writeLimbs c.cpu.mem (c.cpu.reg 12#5) answer) :
    readLimbs out.mem (c.cpu.reg 12#5) = answer := by
  have word (i : Fin 4) : out.mem.read64 (c.cpu.reg 12#5 + BitVec.ofNat 64 (8 * i.val)) = wordAt answer i.val := by
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (result_held c i j)).symm),
      memory, writeLimbs, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  cases answer
  simp [readLimbs, wordAt] at a b d e ⊢
  exact ⟨a, b, d, e⟩

attribute [local irreducible] subtractResidues in
private theorem result_from_agreement {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (memory : final.mem = writeLimbs c.cpu.mem (c.cpu.reg 12#5)
      (subtractResidues (readLimbs c.cpu.mem (c.cpu.reg 10#5)) (readLimbs c.cpu.mem (c.cpu.reg 11#5))
        modulusWords))
    (ret : final.pc = c.cpu.reg 1#5 &&& 18446744073709551614#64)
    (status : final.reg 10#5 = 0)
    (regs : ∀ r ∉ clobbers, final.reg r = c.cpu.reg r) : Result c out := by
  have result := read_result_words c agreement _ memory
  have validRight : ofLE (encodeLimbs (readLimbs c.cpu.mem (c.cpu.reg 11#5))) < modulus := by
    have fit : (readLimbs c.cpu.mem (c.cpu.reg 11#5)).value < 256 ^ 32 := (readLimbs _ _).value_lt
    change ofLE (toLE 32 (readLimbs c.cpu.mem (c.cpu.reg 11#5)).value) < modulus
    rw [EthLib.Base.ByteOrder.ofLE_toLE, Nat.mod_eq_of_lt fit]
    exact c.rightBound
  have bytes := (congrArg encodeLimbs result).trans ((residues_reference _ _ c.leftBound c.rightBound).trans
    (reference_bytes _ _ validRight))
  refine ⟨bytes, decode_of_raw_result validRight bytes,
    agreement.pc.symm.trans (ret.trans (aligned_link _ c.returnAligned)), ?_, ?_, ?_⟩
  · simpa only [CPU.reg, agreement.registers] using status
  · intro r independent
    exact (by simp only [CPU.reg, agreement.registers] : out.reg r = final.reg r).trans (regs r independent)
  · intro p held outside
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, writeLimbs]
    apply writeWords_outside
    exact caller_outside_delta _ c.resultValid p outside

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem native_path {base : Addr} (c : Invocation base) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay riscvInstructions base c.cpu
      (observations code c.cpu) (Crypto.P256.ModAdd.RISCV64.execute code c.cpu) := by
  have exec : c.cpu.mem.canExec base (byteLength riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants riscvInstructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : CallGrants c.cpu := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.left c.leftAligned off aligned fits
    · intro off aligned fits; exact read_grant c.right c.rightAligned off aligned fits
    · intro off aligned fits
      rw [c.pc]
      exact read_grant c.modulus c.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits
  exact Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := riscvInstructions) (ops := code) checked_image (by simpa using c.pc) c.code entry (call_grants grants)
private noncomputable def borrowedCPU {base : Addr} (c : Invocation base) : CPU :=
  c.cpu.write (restrictMem (scopeAt base c.cpu) c.cpu.mem)

private theorem borrowed_words {base : Addr} (c : Invocation base) (p : Addr) :
    readLimbs (borrowedCPU c).mem p = readLimbs c.cpu.mem p := by
  simp only [borrowedCPU, CPU.write, readLimbs, restricted_read64]

private theorem restrict_read_byte {m : Crypto.RISCV64.Memory} {scope : BorrowScope} {p : Addr}
    (held : scope.protected p) (allowed : m.canRead p 1 = true) : (restrictMem scope m).canRead p 1 = true := by
  refine (restricted_read (fun i hi => ?_)).trans allowed
  have eq : i = 0 := by omega
  simpa [eq] using held

private noncomputable def borrowedCall {base : Addr} (c : Invocation base) : Invocation base where
  cpu := borrowedCPU c
  pc := c.pc
  code := by
    change Crypto.Keccak256.CodeLoaded
      (fun p => UInt8.ofBitVec ((restrictMem (scopeAt base c.cpu) c.cpu.mem).read8 p)) base riscvInstructions
    simpa only [restricted_read8] using c.code
  baseAligned := c.baseAligned
  stackAligned := c.stackAligned
  returnAligned := c.returnAligned
  resultAligned := c.resultAligned
  leftAligned := c.leftAligned
  rightAligned := c.rightAligned
  modulusAligned := c.modulusAligned
  codeValid := c.codeValid
  resultValid := c.resultValid
  separateCode := c.separateCode
  separateModulus := c.separateModulus
  separateLeft := c.separateLeft
  separateRight := c.separateRight
  left := ⟨c.left.extent, fun p h => restrict_read_byte (.inl (.inr (.inl h))) (c.left.read p h)⟩
  right := ⟨c.right.extent, fun p h => restrict_read_byte (.inl (.inr (.inr (.inl h)))) (c.right.read p h)⟩
  modulus := ⟨c.modulus.extent, fun p h => restrict_read_byte (.inl (.inr (.inr (.inr h)))) (c.modulus.read p h)⟩
  constantsMatch := (borrowed_words c _).trans c.constantsMatch
  executable := (restricted_exec (code_held c)).trans c.executable
  writable p hit := (restricted_write (fun i hi => by
    have eq : i = 0 := by omega
    simpa [eq] using hit)).trans (c.writable p hit)
  returnSuffix i := by simpa only [borrowedCPU, CPU.write, restricted_read8] using c.returnSuffix i
  leftBound := by
    change (readLimbs (borrowedCPU c).mem (c.cpu.reg 10#5)).value < Crypto.Kzg.FrSub.modulus
    rw [borrowed_words]
    exact c.leftBound
  rightBound := by
    change (readLimbs (borrowedCPU c).mem (c.cpu.reg 11#5)).value < Crypto.Kzg.FrSub.modulus
    rw [borrowed_words]
    exact c.rightBound

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, Scheduled base env.schedule 0 c.cpu (observations code c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observations code c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  have machine := native_path c
  have view := native_path (borrowedCall c)
  have same : SamePublic c.cpu (borrowedCPU c) := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have allowed : ∀ e ∈ observations code c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
    rw [public_trace same]
    exact view.borrowed_accesses (restricted_scope _ _)
  obtain ⟨out, run, agree⟩ := machine.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e member a hit => within_scope (allowed e member a hit)) (fun i hi => code_held c i (by omega))
  have constants : readLimbs c.cpu.mem (constantAddr c.cpu.pc) = modulusWords := by
    rw [c.pc]
    exact c.constantsMatch
  obtain ⟨memory, ret, _, status⟩ := serial_effect c.cpu constants
  rw [← execute_lift] at memory ret status
  exact ⟨out, run, result_from_agreement c agree memory ret status (preserves_registers c.cpu), allowed⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => code.length
  scheduled := fun {base} c env events out => Scheduled base env.schedule 0 c.cpu events out
  costed := fun {base} c env profile events out cost =>
    Scheduled base env.schedule 0 c.cpu events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

private theorem recorded_accesses {base : Addr} (c : Invocation base) {events : List (List Access)}
    (allowed : ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a)) :
    ∀ e ∈ events, ∀ access ∈ e.map memoryEvent, CallAccess (scopeAt base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact allowed e he a member

set_option maxRecDepth 8192 in
private theorem complete : specification.Complete := by
  intro base c env
  obtain ⟨out, path, result, allowed⟩ := scheduled c env
  refine ⟨out, observations code c.cpu, path, ?_, result, recorded_accesses c allowed⟩
  change (observations code c.cpu).length ≤ code.length
  rw [observations_length]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same profile
  obtain ⟨outA, pathA, _, allowedA⟩ := scheduled a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := scheduled b envB
  have agree := public_trace same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observations code a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded_accesses a allowedA, recorded_accesses b allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  window : RAMWindow base (byteLength riscvInstructions + 2)
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.placement {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) : ScheduledCode env.legacy.schedule riscvInstructions base c.cpu := by
  refine ⟨c.code, ⟨env.window, c.executable, sail_image.packed⟩, fun i hi => code_held c i (by omega), ?_⟩
  intro tick cpu allowed
  have cells (j : Nat) (hj : j < byteLength riscvInstructions + 2) :=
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

end Crypto.Kzg.FrSub.RISCV64


namespace Crypto.Kzg.FrSub.RISCV64.kzg_fr_sub

def requirements := sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := equal_for

end Crypto.Kzg.FrSub.RISCV64.kzg_fr_sub

#print axioms Crypto.Kzg.FrSub.RISCV64.kzg_fr_sub.equal
