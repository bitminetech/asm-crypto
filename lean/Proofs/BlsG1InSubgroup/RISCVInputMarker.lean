import Proofs.BlsG1InSubgroup.RISCVEntryFrame

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.Baseline (CallAccess)
open Crypto.RISCV64 (Addr CPU MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions)
open Crypto.HMACSHA256.ARM64 (writeWords_perm)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.BlsG1Double.RISCV64 (ReadWindow)
open Crypto.BlsG1Double (pointRegion)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 3500000

attribute [local irreducible] Probe.scanned runDecoded observations inputProbeEvents
  Crypto.BlsG1InSubgroup.Image.riscvInstructions

theorem retire_input_marker {base : Addr} {s actual : CPU} {env : MemorySchedule (scopeAt base s).protected}
    {tick : Nat} {machine : Machine}
    (pc : s.pc = base) (align : base.toNat % 2 = 0)
    (entry : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (incoming : BorrowAgreement (scopeAt base s).protected s actual)
    (write : Crypto.BlsG1Add.Standard.RISCV64.WriteWindow (fullStack s) s.mem)
    (read : ReadWindow (pointRegion (s.reg 10#5)) s.mem)
    (stackValid : (fullStack s).Valid) (codeValid : (wrapperRegion base).Valid)
    (apart : (fullStack s).Disjoint (wrapperRegion base))
    (permission : ScopedPermissions (scopeAt base s) s.mem)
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
    retire_input_probe (tick := tick) pc align entry placed incoming write read stackValid codeValid apart permission ram board view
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
  have localRights : ScopedPermissions (scopeAt base s) scanned.mem :=
    permission.preserved (fun p => by rw [scanMem,effect.memory,writeWords_perm])
  obtain ⟨final,out,lastRun,finished,stable,agreement,lastAccess⟩ :=
    retire_fragment (tick := tick + events.length) marker_bytes.1 position scannedCode.image
      (wrapper_grants align scannedCode) (show Crypto.AES128CTR.RISCV64.DataGrants inputMarker scanned from
        ⟨rfl,True.intro⟩) frame localRights liveCode ram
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

def inputMarked (s : CPU) : CPU :=
  runDecoded inputMarker (Probe.inputZ.scanned (runDecoded (wrapperSpan 0 16) s))

theorem input_marked_facts (s : CPU) :
    (inputMarked s).reg 2#5 = s.reg 2#5 - 448#64 ∧
    (inputMarked s).reg 9#5 = s.reg 10#5 ∧ (inputMarked s).reg 18#5 = s.reg 11#5 ∧
    SavedImage s (inputMarked s) ∧
    (inputMarked s).mem = (runDecoded (wrapperSpan 0 16) s).mem := by
  let captured := runDecoded (wrapperSpan 0 16) s
  let scanned := Probe.inputZ.scanned captured
  have cap : CaptureEffect s captured := capture_effect s
  have eqMem : (inputMarked s).mem = captured.mem :=
    (input_marker scanned).2.1.trans (Probe.inputZ.scan_result captured).2.2
  have retained (r : Crypto.RISCV64.Reg) (held : r ∈ wrapperRetained) (notMark : r ≠ 19#5) :
      (inputMarked s).reg r = captured.reg r :=
    (input_marker_retains scanned r held notMark).trans (Probe.inputZ.retains captured r held)
  refine ⟨(retained _ (by decide) (by decide)).trans cap.stack,
    (retained _ (by decide) (by decide)).trans cap.point,
    (retained _ (by decide) (by decide)).trans cap.destination,?_,eqMem⟩
  intro i
  rw [eqMem]
  exact capture_saved cap i

#print axioms retire_input_marker
#print axioms input_marked_facts

end Crypto.BlsG1InSubgroup.RISCV64
