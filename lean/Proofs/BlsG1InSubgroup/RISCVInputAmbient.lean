import Proofs.BlsG1InSubgroup.RISCVLaunchAmbient
import Proofs.BlsG1InSubgroup.RISCVProbeAmbient
import Proofs.BlsG1InSubgroup.RISCVInputMarker

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.Baseline (Region)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.RISCV64 (Access)
open Crypto.BlsG1Double.RISCV64 (testCycle)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Double.RISCV64 (ReadWindow)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

attribute [local irreducible] Probe.scanned runDecoded observations
  Crypto.BlsG1InSubgroup.Image.riscvInstructions

theorem retire_input_probe_ambient {base : Addr} {s actual : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base s).protected s actual)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (read : ReadWindow (pointRegion (s.reg 10#5)) s.mem)
    (stackValid : (fullStack s).Valid) (codeValid : (wrapperRegion base).Valid)
    (apart : (fullStack s).Disjoint (wrapperRegion base))
    (pointValid : (originalPoint s).Valid)
    (ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let captured := runDecoded (wrapperSpan 0 16) s
    let events := observations (wrapperSpan 0 16) s ++ inputProbeEvents captured
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected (Probe.inputZ.scanned captured) out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  let captured := runDecoded (wrapperSpan 0 16) s
  have effect : CaptureEffect s captured := capture_effect s
  obtain ⟨middle, live, first, current, system, frame, firstAccess⟩ :=
    retire_capture_ambient (tick := tick) pc align entry placed incoming stackValid write ram board view
  have afterCode := wrapper_code_after_capture entry stackValid codeValid apart frame
  have nativeCode : ScheduledCode env riscvInstructions base captured :=
    wrapper_code_after_capture entry stackValid codeValid apart ⟨rfl,rfl,fun _ _ => rfl⟩
  have position : captured.pc = base + BitVec.ofNat 64 Probe.inputZ.start := by
    rw [effect.pc, pc]
    rfl
  have readable : ReadWindow ⟨Probe.inputZ.address captured,48⟩ captured.mem := by
    intro offset aligned fits
    have addr : Probe.inputZ.address captured + BitVec.ofNat 64 offset =
        s.reg 10#5 + BitVec.ofNat 64 (96 + offset) := by
      change captured.reg 9#5 + 96#64 + BitVec.ofNat 64 offset = _
      rw [effect.point,BitVec.ofNat_add,BitVec.add_assoc]
    have actual := read (96 + offset) (by omega) (by change offset + 8 ≤ 48 at fits; change 96 + offset + 8 ≤ 144; omega)
    rw [show (⟨Probe.inputZ.address captured,48⟩ : Crypto.Baseline.Region).base + BitVec.ofNat 64 offset =
      _ from addr]
    simp only [Access.permitted, effect.memory, pointRegion, Bool.and_eq_true] at actual ⊢
    exact ⟨actual.1, writeWords_canRead _ _ _ _ _ _ actual.2⟩
  have window : (⟨Probe.inputZ.address captured,48⟩ : Region) = slice (originalPoint s) 96 48 := by
    change (⟨captured.reg 9#5 + 96#64,48⟩ : Region) = ⟨s.reg 10#5 + 96#64,48⟩
    rw [effect.point]
  have extent : (⟨Probe.inputZ.address captured,48⟩ : Region).Valid := by
    rw [window]
    exact slice_valid _ _ _ pointValid (by change 96 + 48 ≤ 144; decide) (by decide)
  have held p (inside : (⟨Probe.inputZ.address captured,48⟩ : Region).Contains p) :
      (scopeAt base s).protected p := by
    rw [window] at inside
    exact .inl (.inr (.inr (.inr (.inl
      (slice_inside _ _ _ pointValid (by change 96 + 48 ≤ 144; decide) (by decide) p inside)))))
  obtain ⟨final,out,probe,finalView,stable,agree,lastAccess⟩ :=
    Probe.retire_ambient (tick := tick + (observations (wrapperSpan 0 16) s).length)
      .inputZ position align nativeCode readable extent held frame afterCode ram
      (board.of_system system) current
  refine ⟨final,out,MixedRun.aes first ?_,finalView,system.trans stable,agree,?_⟩
  · simpa only [List.append_nil] using MixedRun.aes probe (MixedRun.nil _ _ _)
  · intro e member a access
    rcases List.mem_append.mp member with h | h
    · exact firstAccess e h a access
    · exact lastAccess e h a access

theorem retire_input_marker_ambient {base : Addr} {s actual : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base s).protected s actual)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (read : ReadWindow (pointRegion (s.reg 10#5)) s.mem)
    (stackValid : (fullStack s).Valid) (codeValid : (wrapperRegion base).Valid)
    (apart : (fullStack s).Disjoint (wrapperRegion base))
    (pointValid : (originalPoint s).Valid)
    (ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let captured := runDecoded (wrapperSpan 0 16) s
    let scanned := Probe.inputZ.scanned captured
    let marked := runDecoded inputMarker scanned
    let leading := observations (wrapperSpan 0 16) s ++ inputProbeEvents captured
    let events := leading ++ observations inputMarker scanned
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base s).protected marked out ∧
      out.pc = base + 60#64 ∧
      out.reg 19#5 = boolWord (scanned.reg 5#5 == 0) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base s) (memoryEvent a) := by
  let captured := runDecoded (wrapperSpan 0 16) s
  let scanned := Probe.inputZ.scanned captured
  let events := observations (wrapperSpan 0 16) s ++ inputProbeEvents captured
  have effect : CaptureEffect s captured := capture_effect s
  have scanMem : scanned.mem = captured.mem := (Probe.inputZ.scan_result captured).2.2
  obtain ⟨middle,live,prefixRun,current,hw,frame,firstAccess⟩ :=
    retire_input_probe_ambient (tick := tick) pc align entry placed incoming write read stackValid codeValid apart pointValid ram board view
  have capturedCode : ScheduledCode env riscvInstructions base captured :=
    wrapper_code_after_capture entry stackValid codeValid apart ⟨rfl,rfl,fun _ _ => rfl⟩
  have scannedCode : ScheduledCode env riscvInstructions base scanned :=
    code_after_child capturedCode (fun j _ => congrArg (·.cells (base + BitVec.ofNat 64 j)) scanMem)
  have liveCode : ScheduledCode env riscvInstructions base live := by
    apply code_after_child scannedCode
    intro j hj
    apply Eq.symm
    apply frame.memory
    exact .inl (.inr (.inr (.inr (.inr (.inl
      (caller_region_contains_offset (wrapperRegion base) codeValid j hj))))))
  have position : scanned.pc = base + 56#64 := by
    calc
      scanned.pc = captured.pc + 24#64 := (Probe.inputZ.scan_result captured).2.1
      _ = base + 56#64 := by rw [effect.pc,pc,BitVec.add_assoc]; rfl
  open Crypto.AES128CTR.RISCV64 in
  have trace : observations inputMarker (Crypto.BlsFp6Mul.RISCV64.view (scopeAt base s) scanned) =
      observations inputMarker scanned := by
    exact (public_path (s := Crypto.BlsFp6Mul.RISCV64.view (scopeAt base s) scanned) (t := scanned)
      (show publicPath inputMarker [] = some [] from by decide +kernel)
      ⟨rfl, fun _ _ => rfl⟩).1
  obtain ⟨final,out,lastRun,finished,stable,agreement,lastAccess⟩ :=
    retire_fragment_ambient (tick := tick + events.length) marker_bytes.1 position align
      scannedCode liveCode frame ⟨rfl,True.intro⟩ ⟨rfl,True.intro⟩ trace ram
      (board.of_system hw) current
  have mark := input_marker scanned
  have next : out.pc = base + 60#64 := by
    calc
      out.pc = (runDecoded inputMarker scanned).pc := agreement.pc.symm
      _ = scanned.pc + 4#64 := mark.2.2
      _ = base + 60#64 := by rw [position,BitVec.add_assoc]; rfl
  have value : out.reg 19#5 = boolWord (scanned.reg 5#5 == 0) := by
    rw [← mark.1]
    unfold CPU.reg
    rw [agreement.registers]
  refine ⟨final,out,prefixRun.append ?_,finished,hw.trans stable,agreement,next,value,?_⟩
  · simpa only [List.append_nil] using MixedRun.aes lastRun (MixedRun.nil _ _ _)
  · intro e member a happens
    exact (List.mem_append.mp member).elim
      (fun h => firstAccess e h a happens) (fun h => lastAccess e h a happens)

#print axioms retire_input_marker_ambient

end Crypto.BlsG1InSubgroup.RISCV64
