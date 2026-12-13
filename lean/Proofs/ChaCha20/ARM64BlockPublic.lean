import Proofs.ChaCha20.ARM64Scheduling
import Proofs.Keccak256.ARM64Public

namespace Crypto.ChaCha20.ARM64

open Crypto.ARM64.Imported
open Crypto.Keccak256.ARM64 (successors)

/-- Only addresses, the link, and the round count are needed to generate
the block's architectural observations. The initial counter is secret. -/
def blockPublicGPR (offset : Nat) (r : BitVec 5) : Bool :=
  let reg := r.toNat
  decide (reg = 30 ∨
    (reg = 0 ∧ offset ≤ 0x0c) ∨ (reg = 1 ∧ offset ≤ 0x14) ∨ (reg = 2 ∧ offset ≤ 0x10) ∨
    (reg = 17 ∧ 0x10 ≤ offset ∧ offset ≤ 0x24) ∨
    (reg = 16 ∧ ((0x14 ≤ offset ∧ offset ≤ 0x2c) ∨
      (0x54 ≤ offset ∧ offset ≤ 0x298))))

def blockPublicFlags (offset : Nat) : Bool := offset == 0x1d8

def blockPublicReg (offset : Nat) : Arm64.Reg → Bool
  | .sp | .xzr => true
  | .gpr r => (r == 31#5) || blockPublicGPR offset r

def publicSpill (offset : Address) : Prop := offset = 0#64 ∨ offset = 8#64 ∨ offset = 16#64 ∨ offset = 24#64
instance (offset : Address) : Decidable (publicSpill offset) := by unfold publicSpill; infer_instance

def spillingPointer (i : Arm64.Instr) : Option Address :=
  match i with
  | .ldr width mem signed dst (.Offset .sp off) =>
    if width = .W64 ∧ mem = .X64 ∧ signed = false ∧ dst = .x16 ∧ publicSpill off
      then some off else none
  | _ => none

def blockResultSources (i : Arm64.Instr) (r : BitVec 5) : Option (List Arm64.Reg) :=
  if r = 16#5 ∧ (spillingPointer i).isSome then some [] else resultSources i r

def blockObservesPublic (offset : Nat) (i : Arm64.Instr) : Bool :=
  (accessRegisters i).all (blockPublicReg offset) &&
    (match i with
      | .bCond .. => blockPublicFlags offset
      | .cbz _ _ r _ | .ret r => blockPublicReg offset r
      | _ => true) &&
    (ordinaryObservationForm i || decide (i = .addSubImm .W64 .SUB .sp .sp 32#12 false ∨
      i = .addSubImm .W64 .ADD .sp .sp 32#12 false))

def blockTransfersPublic (before after : Nat) (i : Arm64.Instr) : Bool :=
  (List.range 31).all (fun index =>
    let r := BitVec.ofNat 5 index
    !blockPublicGPR after r || ((blockResultSources i r).map (List.all · (blockPublicReg before))).getD false) &&
  (!blockPublicFlags after || ((flagSources i).map (List.all · (blockPublicReg before))).getD false)

def blockPublicSite (site : Nat × Arm64.Instr) : Bool :=
  let (off, i) := site
  blockObservesPublic off i && (successors off i).all fun next =>
    decide (next < blockSize) && blockTransfersPublic off next i

set_option maxRecDepth 16384 in
set_option maxHeartbeats 23000000 in
theorem block_public_sites : (blockCode.map (List.all · blockPublicSite)).getD false = true := by
  decide +kernel

structure BlockPublicAt (offset : Nat) (s t : Arm64.State) : Prop where
  pc : s.pc = t.pc
  stack : s.sp = t.sp
  registers : ∀ r, blockPublicGPR offset r = true → s.readReg64 (.gpr r) = t.readReg64 (.gpr r)
  flags : blockPublicFlags offset = true → s.pstate = t.pstate

theorem BlockPublicAt.read {offset : Nat} {s t : Arm64.State} (h : BlockPublicAt offset s t)
    (r : Arm64.Reg) (visible : blockPublicReg offset r = true) : s.readReg64 r = t.readReg64 r := by
  cases r with
  | sp => exact h.stack
  | xzr => rfl
  | gpr i =>
    by_cases zero : i = 31#5
    · simp [Arm64.State.readReg64, zero]
    · exact h.registers i (by simpa [blockPublicReg, zero] using visible)

def PublicSpills (s t : Arm64.State) : Prop :=
  ∀ off, publicSpill off → s.mem.read64 (s.sp + off) = t.mem.read64 (t.sp + off)

theorem block_observation {off : Nat} {i : Arm64.Instr} {s t : Arm64.State}
    (checked : blockObservesPublic off i = true) (h : BlockPublicAt off s t)
    (left : (execute i s).status = .Running) (right : (execute i t).status = .Running) :
    instructionObservation i s = instructionObservation i t := by
  simp only [blockObservesPublic, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at checked
  have regs : RegistersAgree (accessRegisters i) s t :=
    fun r used => h.read r (List.all_eq_true.mp checked.1.1 r used)
  rcases checked.2 with ordinary | rfl | rfl
  · have control : ControlAgree i s t := by
      cases i <;> try trivial
      · exact h.flags checked.1.2
      · exact h.read _ checked.1.2
      · exact h.read _ checked.1.2
    exact ordinary_observation_eq i s t ordinary h.pc h.stack regs control left right
  · exact sp_immediate_observation_eq .SUB 32#12 false s t h.pc h.stack
  · exact sp_immediate_observation_eq .ADD 32#12 false s t h.pc h.stack

private theorem reload_shape {i : Arm64.Instr} {off : Address} (h : spillingPointer i = some off) :
    i = .ldr .W64 .X64 false .x16 (.Offset .sp off) ∧ publicSpill off := by
  cases i <;> simp only [spillingPointer, reduceCtorEq] at h
  case ldr width memwidth signed dst addr =>
    cases addr <;> try simp only [spillingPointer, reduceCtorEq] at h
    rename_i base delta
    cases base <;> simp only [spillingPointer, reduceCtorEq] at h
    split at h
    · rename_i good
      obtain ⟨rfl, rfl, rfl, rfl, spill⟩ := good
      cases h
      exact ⟨rfl, spill⟩
    · contradiction

private theorem reload_reads (s : Arm64.State) (off : Address)
    (live : (execute (.ldr .W64 .X64 false .x16 (.Offset .sp off)) s).status = .Running) :
    (execute (.ldr .W64 .X64 false .x16 (.Offset .sp off)) s).readReg64 .x16 =
      s.mem.read64 (s.sp + off) := by
  have aligned : s.spAligned = true := by
    by_contra bad
    have failed := Bool.eq_false_iff.mpr bad
    simp [execute, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, failed] at live
  have readable : s.mem.canRead (s.sp + off) 8 = true := by
    by_contra bad
    have failed := Bool.eq_false_iff.mpr bad
    simp [execute, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
      Arm64.AddrMode.baseReg, Arm64.evalAddrMode, aligned, failed] at live
  simp [execute, Arm64.execInstWithSvc, Arm64.checkAddrSPAligned, Arm64.checkRegSPAligned,
    Arm64.AddrMode.baseReg, Arm64.evalAddrMode, aligned, readable, Arm64.Memory.readSized,
    Arm64.State.readReg, Arm64.State.writeReg, Arm64.Reg.x16]

theorem block_transfer {before after : Nat} {i : Arm64.Instr} {s t : Arm64.State}
    (checked : blockTransfersPublic before after i = true) (h : BlockPublicAt before s t)
    (spills : (spillingPointer i).isSome = true → PublicSpills s t)
    (obs : instructionObservation i s = instructionObservation i t)
    (left : (execute i s).status = .Running) (right : (execute i t).status = .Running) :
    BlockPublicAt after (execute i s) (execute i t) := by
  simp only [blockTransfersPublic, Bool.and_eq_true] at checked
  refine ⟨congrArg InstructionObservation.nextPC obs, congrArg InstructionObservation.nextSP obs, ?_, ?_⟩
  · intro r visible
    have bound : r.toNat < 31 := by
      have := r.isLt
      simp only [blockPublicGPR, decide_eq_true_eq] at visible
      omega
    have accepted := List.all_eq_true.mp checked.1 r.toNat (List.mem_range.mpr bound)
    simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, visible, Bool.not_true, Bool.false_or] at accepted
    by_cases reload : r = 16#5 ∧ (spillingPointer i).isSome
    · obtain ⟨rfl, known⟩ := reload
      obtain ⟨off, slot⟩ := Option.isSome_iff_exists.mp known
      have ⟨form, good⟩ := reload_shape slot
      have agree := spills known off good
      subst i
      rw [reload_reads s off left, reload_reads t off right]
      exact agree
    · apply result_sources_sound i r s t h.pc
      cases source : resultSources i r with
      | none => simp [blockResultSources, reload, source] at accepted
      | some regs =>
        have visibleRegs : regs.all (blockPublicReg before) = true := by
          simpa [blockResultSources, reload, source] using accepted
        rw [ResultInputsAgree, source]
        exact fun reg member => h.read reg (List.all_eq_true.mp visibleRegs reg member)
  · intro visible
    have accepted := checked.2
    simp only [visible, Bool.not_true, Bool.false_or] at accepted
    apply flag_sources_sound i s t
    cases found : flagSources i with
    | none => simp [found] at accepted
    | some regs =>
      simp only [found, Option.map_some, Option.getD_some] at accepted
      rw [FlagInputsAgree, found]
      exact fun reg member => h.read reg (List.all_eq_true.mp accepted reg member)

end Crypto.ChaCha20.ARM64
