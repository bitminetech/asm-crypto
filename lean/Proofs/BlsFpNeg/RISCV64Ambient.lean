import Proofs.BlsFpNeg.RISCV64StandardEqual
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.BlsFpNeg.ARM64Serial
import Proofs.BlsFpSub.RISCVEffects
import Proofs.BlsFpNeg.RISCV64StandardSailImage
import Proofs.BlsFpNeg.EthLibAdapter
import Proofs.HMACSHA256.RISCV64SailCall

namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual.Ambient


open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read8 restricted_read64 restricted_read restricted_write restricted_exec restricted_scope)
open Crypto.Baseline
open Crypto.BlsFpNeg (Words modulusWords negateWords ethlibReference)
open Crypto.BlsFpNeg.RISCV64.Standard (memoryWords prefix_effect entryMoves riscvModulusOffset)
open Crypto.BlsFpSub.RISCV64 (readLimbs)
open Crypto.BlsFpNeg.ARM64 (writeWords)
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
local notation "Loaded" => Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpNeg.StandardImage.riscvInstructions
local notation "Scheduled" => Crypto.P256.ModAdd.RISCV64.Linked.Scheduled Crypto.BlsFpNeg.StandardImage.riscvInstructions

def entryConstantAddr (base : Addr) : Addr := base + BitVec.ofNat 64 Crypto.BlsFpNeg.StandardImage.riscvModulusOffset

def resultRegion (s : CPU) : Region := ⟨s.reg 11#5, 48⟩
def inputRegion (s : CPU) : Region := ⟨s.reg 10#5, 48⟩
def modulusRegion (base : Addr) : Region := ⟨entryConstantAddr base, 48⟩
def codeRegion (base : Addr) : Region := ⟨base, byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2⟩

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨
    (inputRegion s).Contains p ∧ ¬(resultRegion s).Contains p ∨
    (modulusRegion base).Contains p
  exclusive p := (resultRegion s).Contains p

abbrev Readable := Crypto.BlsFpNeg.RISCV64.Standard.Actual.Readable

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : Loaded base cpu.mem
  baseAligned : base.toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  resultAligned : (cpu.reg 11#5).toNat % 8 = 0
  inputAligned : (cpu.reg 10#5).toNat % 8 = 0
  modulusAligned : (entryConstantAddr base).toNat % 8 = 0
  codeValid : (codeRegion base).Valid
  resultValid : (resultRegion cpu).Valid
  separateInput : (resultRegion cpu).Disjoint (inputRegion cpu)
  separateCode : (resultRegion cpu).Disjoint (codeRegion base)
  separateModulus : (resultRegion cpu).Disjoint (modulusRegion base)
  input : Readable (inputRegion cpu) cpu.mem
  modulus : Readable (modulusRegion base) cpu.mem
  constantsMatch : readLimbs cpu.mem (entryConstantAddr base) = modulusWords
  executable : cpu.mem.canExec base (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
  writable : ∀ p, (resultRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  inputBound : (readLimbs cpu.mem (cpu.reg 10#5)).value < Crypto.BlsFpNeg.modulus

noncomputable def clipped {base : Addr} (c : Invocation base) : Crypto.BlsFpNeg.RISCV64.Standard.Actual.Invocation base := by
  let sc := scopeAt base c.cpu
  have sameScope : scopeAt base (view sc c.cpu) = sc := by
    simp [sc, scopeAt, inputRegion, resultRegion]
  refine { cpu := view sc c.cpu
           pc := by simpa using c.pc
           code := ?_
           baseAligned := c.baseAligned
           stackAligned := by simpa using c.stackAligned
           returnAligned := by simpa using c.returnAligned
           resultAligned := by simpa using c.resultAligned
           inputAligned := by simpa using c.inputAligned
           modulusAligned := c.modulusAligned
           codeValid := c.codeValid
           resultValid := by simpa [resultRegion] using c.resultValid
           separateInput := by simpa [resultRegion, inputRegion] using c.separateInput
           separateCode := by simpa [resultRegion] using c.separateCode
           separateModulus := by simpa [resultRegion] using c.separateModulus
           input := ?_, modulus := ?_, constantsMatch := ?_, executable := ?_, writable := ?_
           permissions := ?_, inputBound := ?_ }
  · intro i hi
    change UInt8.ofBitVec ((view sc c.cpu).mem.read8 (base + BitVec.ofNat 64 i)) = _
    rw [view_mem, restricted_read8]
    exact c.code i hi
  · refine ⟨by simpa [inputRegion] using c.input.extent, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      have outside : ¬(resultRegion c.cpu).Contains p := fun h => c.separateInput p ⟨h, by simpa [inputRegion] using hp⟩
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inl ⟨by simpa [inputRegion] using hp, outside⟩))))]
    exact c.input.read p (by simpa [inputRegion] using hp)
  · refine ⟨c.modulus.extent, ?_⟩
    intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.protected p from Or.inl (Or.inr (Or.inr hp))))]
    exact c.modulus.read p hp
  · simpa [view_mem, readLimbs] using c.constantsMatch
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact Or.inl (Or.inl (caller_region_contains_offset _ c.codeValid _ hi)))]
    exact c.executable
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa [sc, scopeAt, resultRegion] using hp)]
    exact c.writable p (by simpa [resultRegion] using hp)
  · change ScopedPermissions (scopeAt base (view sc c.cpu)) (view sc c.cpu).mem
    rw [sameScope, view_mem]
    exact restricted_scope sc c.cpu.mem
  · simpa [view_mem, readLimbs] using c.inputBound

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

private theorem code_held {base : Addr} (c : Invocation base) (j : Nat) (hi : j < byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) :
    (scopeAt base c.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ c.codeValid _ hi))

private theorem result_held {base : Addr} (c : Invocation base) (i : Fin 6) (j : Fin 8) :
    (scopeAt base c.cpu).protected (c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply caller_region_contains_offset _ c.resultValid
  change 8 * i.val + j.val < 48
  have := i.isLt
  have := j.isLt
  omega

private def clobbers : List Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

set_option maxRecDepth 8192 in
private theorem preserves_registers (s : CPU) (r : Reg) (kept : r ∉ clobbers) : (Crypto.AES128CTR.RISCV64.runDecoded genericCode s).reg r = s.reg r := by
  have checked : genericCode.all (fun op => op.registerTarget.all clobbers.contains) = true := by decide +kernel
  apply run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

private def expected (s : CPU) : Nat := ethlibReference (readLimbs s.mem (s.reg 10#5)).bytes

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  fieldValue : (readLimbs out.mem (c.cpu.reg 11#5)).value = expected c.cpu
  status : out.reg 10#5 = 0#64
  returns : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ clobbers, out.reg r = c.cpu.reg r
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(resultRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem read_result_words {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (answer : Words) (memory : final.mem = writeWords c.cpu.mem (c.cpu.reg 11#5) answer) :
    readLimbs out.mem (c.cpu.reg 11#5) = answer := by
  have word (i : Fin 6) : out.mem.read64 (c.cpu.reg 11#5 + BitVec.ofNat 64 (8 * i.val)) = nthWord answer i.val := by
    rw [read64_eq_of_cells _ (fun j => (agreement.memory _ (result_held c i j)).symm),
      memory, writeWords, writeWords_word _ _ _ _ _ i.isLt (by decide)]
    rfl
  have a := word 0
  have b := word 1
  have d := word 2
  have e := word 3
  have f := word 4
  have g := word 5
  cases answer
  simp [readLimbs, nthWord] at a b d e f g ⊢
  exact ⟨a, b, d, e, f, g⟩

attribute [local irreducible] negateWords in
private theorem result_from_agreement {base : Addr} (c : Invocation base) {final out : CPU}
    (agreement : BorrowAgreement (scopeAt base c.cpu).protected final out)
    (memory : final.mem = writeWords c.cpu.mem (c.cpu.reg 11#5)
      (negateWords (readLimbs c.cpu.mem (c.cpu.reg 10#5))))
    (status : final.reg 10#5 = 0#64)
    (ret : final.pc = c.cpu.reg 1#5 &&& 18446744073709551614#64)
    (regs : ∀ r ∉ clobbers, final.reg r = c.cpu.reg r) : Result c out := by
  have result := read_result_words c agreement _ memory
  refine ⟨?_, ?_, agreement.pc.symm.trans (ret.trans (aligned_link _ c.returnAligned)), ?_, ?_⟩
  · exact (congrArg Words.value result).trans (negateWords_ethlib _ c.inputBound)
  · exact (by simp only [CPU.reg, agreement.registers] : out.reg 10#5 = final.reg 10#5).trans status
  · intro r independent
    exact (by simp only [CPU.reg, agreement.registers] : out.reg r = final.reg r).trans (regs r independent)
  · intro p held outside
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, writeWords]
    apply writeWords_outside
    exact caller_outside_delta _ c.resultValid p outside

private theorem replay_deterministic {bytes : List (Array UInt8)} {base : Addr} {s t u : CPU}
    {events events2 : List (List Access)}
    (first : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events t)
    (second : Crypto.P256.ModAdd.RISCV64.Linked.Replay bytes base s events2 u)
    (length : events.length = events2.length) : t = u := by
  induction first generalizing u events2 with
  | nil =>
    cases second with
    | nil => rfl
    | step => simp at length
  | @step s t op events fetch grants tail ih =>
    cases second with
    | nil => simp at length
    | step fetched permitted remaining =>
      have eq := Option.some.inj (fetch.symm.trans fetched)
      subst eq
      apply ih remaining
      simpa using length

set_option maxRecDepth 8192 in
set_option maxHeartbeats 11000000 in
private theorem scheduled {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out, Scheduled base env.schedule 0 c.cpu (observations genericCode c.cpu) out ∧ Result c out ∧
      ∀ e ∈ observations genericCode c.cpu, ∀ a ∈ e, CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
  have exec : c.cpu.mem.canExec base (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have entry : CodeGrants Crypto.BlsFpNeg.StandardImage.riscvInstructions base c.cpu := ⟨c.baseAligned, exec⟩
  have grants : EntryGrants c.cpu := by
    refine ⟨?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant c.input c.inputAligned off aligned fits
    · intro off aligned fits
      rw [c.pc]
      exact read_grant c.modulus c.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant c.resultValid c.writable c.resultAligned off aligned fits
  have machine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := Crypto.BlsFpNeg.StandardImage.riscvInstructions) (ops := genericCode) checked_image (by simpa using c.pc) c.code entry (entry_grants grants)
  let small := clipped c
  have smallExec : small.cpu.mem.canExec base (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp small.executable i (by omega))
  have smallEntry : CodeGrants Crypto.BlsFpNeg.StandardImage.riscvInstructions base small.cpu := ⟨small.baseAligned, smallExec⟩
  have smallGrants : EntryGrants small.cpu := by
    refine ⟨?_, ?_, ?_⟩
    · intro off aligned fits; exact read_grant small.input small.inputAligned off aligned fits
    · intro off aligned fits
      rw [small.pc]
      exact read_grant small.modulus small.modulusAligned off aligned fits
    · intro off aligned fits; exact write_grant small.resultValid small.writable small.resultAligned off aligned fits
  have smallMachine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay
    (bytes := Crypto.BlsFpNeg.StandardImage.riscvInstructions) (ops := genericCode)
    checked_image (by simpa using small.pc) small.code smallEntry (entry_grants smallGrants)
  have held := smallMachine.borrowed_accesses small.permissions
  have trace : observations genericCode small.cpu = observations genericCode c.cpu :=
    entry_public ⟨rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨restored, restoredPath, restoredView, restoredFrame⟩ :=
    Crypto.BlsFp6Mul.RISCV64.restore_replay smallMachine c.cpu rfl
  have allowed : ∀ e ∈ observations genericCode c.cpu, ∀ a ∈ e,
      CallAccess (scopeAt base c.cpu) (memoryEvent a) := by
    rw [← trace]
    change ∀ e ∈ observations genericCode small.cpu, ∀ a ∈ e,
      CallAccess (scopeAt base c.cpu) (memoryEvent a) at held
    exact held
  rw [trace] at restoredPath
  have sameEnd := replay_deterministic restoredPath machine rfl
  subst restored
  obtain ⟨out, run, agree⟩ := restoredPath.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e member a hit => within_scope (allowed e member a hit)) (fun i hi => code_held c i (by omega))
  have constants : readLimbs c.cpu.mem (entryConstantAddr c.cpu.pc) = modulusWords := by
    rw [c.pc]
    exact c.constantsMatch
  obtain ⟨dst, src, link, stack, mem, pc⟩ := prefix_effect c.cpu
  have tableAddr : (Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).pc + BitVec.ofNat 64 riscvModulusOffset = entryConstantAddr base := by
    rw [pc, c.pc]
    simp [entryConstantAddr, riscvModulusOffset, Crypto.BlsFpNeg.StandardImage.riscvModulusOffset, BitVec.add_assoc]
  have pool : memoryWords (Crypto.Poly1305.RISCV64.execute entryMoves c.cpu)
      ((Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).pc + BitVec.ofNat 64 riscvModulusOffset) = modulusWords := by
    rw [tableAddr]
    simpa [memoryWords, readLimbs, mem] using c.constantsMatch
  have valid : (memoryWords c.cpu (c.cpu.reg 10#5)).value < Crypto.BlsFpNeg.modulus := by
    simpa [memoryWords, readLimbs] using c.inputBound
  have dv : (Region.mk ((Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).reg 10#5) 48).Valid := by
    rw [dst]; exact c.resultValid
  have pv : (Region.mk ((Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).pc + BitVec.ofNat 64 riscvModulusOffset) 48).Valid := by
    rw [tableAddr]; exact c.modulus.extent
  have sep : (Region.mk ((Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).reg 10#5) 48).Disjoint
      (Region.mk ((Crypto.Poly1305.RISCV64.execute entryMoves c.cpu).pc + BitVec.ofNat 64 riscvModulusOffset) 48) := by
    rw [dst, tableAddr]; exact c.separateModulus
  obtain ⟨memory, ret, status, _⟩ := entry_serial c.cpu pool valid dv pv sep
  change BorrowAgreement (scopeAt base c.cpu).protected (Crypto.AES128CTR.RISCV64.runDecoded genericCode c.cpu) out at agree
  rw [generic_effect] at agree
  have regs := preserves_registers c.cpu
  rw [generic_effect] at regs
  have memResult : (Crypto.Poly1305.RISCV64.execute fullCode c.cpu).mem =
      writeWords c.cpu.mem (c.cpu.reg 11#5) (negateWords (readLimbs c.cpu.mem (c.cpu.reg 10#5))) := by
    simpa [writeResult, writeWords, memoryWords, readLimbs] using memory
  exact ⟨out, run, result_from_agreement c agree memResult status ret regs, allowed⟩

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
  result := Result
  stepBound := fun _ => genericCode.length
  scheduled := fun {base} c env events out => Scheduled base env.schedule 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    Scheduled base env.schedule 0 c.cpu events out ∧ cost = events.length
  samePublic a b := EntryPublic a.cpu b.cpu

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
  refine ⟨out, observations genericCode c.cpu, path, ?_, result, recorded_accesses c allowed⟩
  change (observations genericCode c.cpu).length ≤ genericCode.length
  rw [observations_length]

private theorem timing : OwnedTiming specification := by
  intro base a b envA envB same _
  obtain ⟨outA, pathA, _, allowedA⟩ := scheduled a envA
  obtain ⟨outB, pathB, _, allowedB⟩ := scheduled b envB
  have agree := entry_public same
  rw [← agree] at pathB allowedB
  exact ⟨outA, outB, observations genericCode a.cpu, _, ⟨pathA, rfl⟩, ⟨pathB, rfl⟩,
    recorded_accesses a allowedA, recorded_accesses b allowedB⟩

structure SailEnvironment {base : Addr} (c : Invocation base) where
  legacy : c.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  window : RAMWindow base (byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2)
  ram : ∀ p, (scopeAt base c.cpu).protected p → RAMWindow p 1

private theorem SailEnvironment.placement {base : Addr} {c : Invocation base}
    (env : SailEnvironment c) : ScheduledCode env.legacy.schedule Crypto.BlsFpNeg.StandardImage.riscvInstructions base c.cpu := by
  refine ⟨c.code, ⟨env.window, c.executable, sail_image.packed⟩, fun i hi => code_held c i (by omega), ?_⟩
  intro tick cpu allowed
  have cells (j : Nat) (hj : j < byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) :=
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
  sailTransfer.equal complete timing (fun _ => ()) (fun h => h.1)

end Crypto.BlsFpNeg.RISCV64.Standard.Actual.Ambient


namespace Crypto.BlsFpNeg.RISCV64.Standard.Actual.Ambient.bls_fp_neg

def requirements := sailTransfer.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := equal_for

end Crypto.BlsFpNeg.RISCV64.Standard.Actual.Ambient.bls_fp_neg

#print axioms Crypto.BlsFpNeg.RISCV64.Standard.Actual.Ambient.bls_fp_neg.equal
