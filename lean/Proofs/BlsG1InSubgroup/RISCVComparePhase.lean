import Proofs.BlsG1InSubgroup.RISCVOutputProbe
import Proofs.BlsG1InSubgroup.RISCVProbeAmbient
import Proofs.BlsG1InSubgroup.RISCVLaunchAmbient

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent reg_put reg_advance pc_advance)
open Crypto.RISCV64.SailPort (Machine StateAgrees SystemRegistersAgree ScheduledCode RAMWindow ScalarBoard)
open Crypto.Baseline (CallAccess Region)
open Crypto.BlsFp12Conjugate (slice_valid slice_inside)
open Crypto.BlsG1InSubgroup.Image (riscvInstructions)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Poly1305.RISCV64 (execute scalar Op)
open Crypto.AES128CTR.RISCV64 (runDecoded run_core observations DataGrants publicPath)
open Crypto.BlsG1Double.RISCV64 (loop ReadWindow)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp)

set_option maxRecDepth 16000
set_option maxHeartbeats 7500000

structure CompareSetup (s out : CPU) : Prop where
  pc : out.pc = s.pc + 12#64
  count : out.reg 7#5 = 6#64
  zero : out.reg 5#5 = 0#64
  left : out.reg 29#5 = s.reg 2#5 + 288#64
  right : out.reg 30#5 = s.reg 2#5 + 240#64
  memory : out.mem = s.mem

theorem compare_setup (s : CPU) : CompareSetup s (execute compareArgs s) := by
  constructor <;>
    simp [compareArgs,execute,scalar,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
      reg_put,reg_advance,pc_advance,BitVec.add_assoc]

def comparisonMarked (s : CPU) := runDecoded compareMarker (loop compareCycle 6 (execute compareArgs s))

theorem compare_phase_effect {s : CPU} {p q : Fp} {finite : Bool}
    (left : FieldValue s (s.reg 2#5 + 288#64) p)
    (right : FieldValue s (s.reg 2#5 + 240#64) q)
    (flag : s.reg 20#5 = boolWord finite) :
    (comparisonMarked s).reg 20#5 = boolWord (finite && FieldOps.beq p q) ∧
      (comparisonMarked s).mem = s.mem ∧
      (comparisonMarked s).pc = s.pc + 46#64 ∧
      ∀ r ∈ wrapperRetained, r ≠ 20#5 → (comparisonMarked s).reg r = s.reg r := by
  let ready := execute compareArgs s
  let compared := loop compareCycle 6 ready
  have setup : CompareSetup s ready := compare_setup s
  have finished := compare_loop ready setup.count 6 (by decide)
  have word := compare_words ready setup.count setup.zero
  have retained := compare_retains s
  have finiteFlag : compared.reg 20#5 = boolWord finite :=
    (retained 20#5 (by decide)).trans flag
  have marked := compare_marker compared finite finiteFlag
  have same : (compared.reg 5#5 == 0#64) = FieldOps.beq p q := by
    let lhs := readWords ready.mem (ready.reg 29#5)
    let rhs := readWords ready.mem (ready.reg 30#5)
    have scanValue : compared.reg 5#5 = (Crypto.BlsG1Add.xorWords lhs rhs).orReduce := word
    have a : lhs.value = fromFp p := by unfold lhs; rw [setup.memory,setup.left]; exact left
    have b : rhs.value = fromFp q := by unfold rhs; rw [setup.memory,setup.right]; exact right
    refine (congrArg (· == 0#64) scanValue).trans ((Crypto.BlsG1Add.equality_reduce lhs rhs).trans ?_)
    simpa only [beq_iff_eq] using Crypto.BlsG1InSubgroup.encoded_words_equal lhs rhs p q a b
  refine ⟨?_,marked.2.1.trans (finished.mem.trans setup.memory),?_,?_⟩
  · exact marked.1.trans (congrArg (fun b => boolWord (finite && b)) same)
  · have loopPC : compared.pc = ready.pc + 26#64 := finished.pc.trans (if_pos rfl)
    calc
      (comparisonMarked s).pc = compared.pc + 8#64 := marked.2.2
      _ = s.pc + 46#64 := by rw [loopPC,setup.pc,BitVec.add_assoc,BitVec.add_assoc]; rfl
  · intro r kept other
    exact (compare_marker_retains compared r kept other).trans (retained r kept)

attribute [local irreducible] runDecoded observations loop execute riscvInstructions

theorem live_wrapper_code {base : Addr} {initial s actual : CPU}
    {env : MemorySchedule (scopeAt base initial).protected}
    (code : ScheduledCode env riscvInstructions base s) (valid : (wrapperRegion base).Valid)
    (agreement : BorrowAgreement (scopeAt base initial).protected s actual) :
    ScheduledCode env riscvInstructions base actual := by
  apply code_after_child code
  intro j hj
  apply Eq.symm
  apply agreement.memory
  exact .inl (.inr (.inr (.inr (.inr (.inl (caller_region_contains_offset _ valid j hj))))))

theorem retire_comparison_phase {base : Addr} {initial s actual : CPU}
    {env : MemorySchedule (scopeAt base initial).protected} {tick : Nat} {machine : Machine}
    {p q : Fp} {finite : Bool}
    (pc : s.pc = base + 180#64) (align : base.toNat % 2 = 0)
    (code : ScheduledCode env riscvInstructions base s)
    (placed : ScheduledCode env riscvInstructions base actual)
    (valid : (wrapperRegion base).Valid)
    (incoming : BorrowAgreement (scopeAt base initial).protected s actual)
    (stackValid : (fullStack initial).Valid)
    (stack : s.reg 2#5 = initial.reg 2#5 - 448#64)
    (read : ReadWindow (fullStack initial) s.mem)
    (left : FieldValue s (s.reg 2#5 + 288#64) p)
    (right : FieldValue s (s.reg 2#5 + 240#64) q)
    (flag : s.reg 20#5 = boolWord finite)
    (ram : ∀ p, (scopeAt base initial).protected p → RAMWindow p 1)
    (board : ScalarBoard machine) (view : StateAgrees machine actual) :
    let ready := execute compareArgs s
    let compared := loop compareCycle 6 ready
    let events := observations (compareArgs.map .core) s ++
      (loopObservations compareCycle ready 6 ++ observations compareMarker compared)
    ∃ final out, MixedRun env tick machine actual events final out ∧
      StateAgrees final out ∧ SystemRegistersAgree machine final ∧
      BorrowAgreement (scopeAt base initial).protected (comparisonMarked s) out ∧
      out.reg 20#5 = boolWord (finite && FieldOps.beq p q) ∧
      out.pc = base + 226#64 ∧
      (∀ a, (scopeAt base initial).protected a → out.mem.cells a = s.mem.cells a) ∧
      (∀ r ∈ wrapperRetained, r ≠ 20#5 → out.reg r = s.reg r) ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scopeAt base initial) (memoryEvent a) := by
  let ready := execute compareArgs s
  let compared := loop compareCycle 6 ready
  let firstEvents := observations (compareArgs.map .core) s
  let scanEvents := loopObservations compareCycle ready 6
  have setup : CompareSetup s ready := compare_setup s
  have setupGrants (cpu : CPU) : DataGrants (compareArgs.map .core) cpu := by
    unfold compareArgs
    repeat' constructor
  obtain ⟨firstMachine,firstOut,first,firstView,firstSystem,firstAgreement,firstRights⟩ :=
    retire_fragment_ambient (tick := tick) compare_checked.1 pc align code placed incoming
      (setupGrants s) (setupGrants _)
      (view_observations _ s (show publicPath (compareArgs.map .core) [] = some [] by decide +kernel)) ram board view
  rw [run_core] at firstAgreement
  have readyCode : ScheduledCode env riscvInstructions base ready :=
    code_after_child code (fun j _ => congrArg (·.cells (base + BitVec.ofNat 64 j)) setup.memory)
  have readyPC : ready.pc = base + 192#64 := by rw [setup.pc,pc,BitVec.add_assoc]; rfl
  have scratchWindow (atOffset : Nat) (fits : atOffset + 48 ≤ 336) (alignOff : atOffset % 8 = 0) :
      ReadWindow ⟨s.reg 2#5 + BitVec.ofNat 64 atOffset,48⟩ ready.mem := by
    intro off aligned inside
    have addr : s.reg 2#5 + BitVec.ofNat 64 atOffset + BitVec.ofNat 64 off =
        (fullStack initial).base + BitVec.ofNat 64 (2048 + atOffset + off) := by
      unfold fullStack
      rw [stack,BitVec.ofNat_add,BitVec.ofNat_add]
      bv_omega
    rw [setup.memory, show (⟨s.reg 2#5 + BitVec.ofNat 64 atOffset,48⟩ : Crypto.Baseline.Region).base +
      BitVec.ofNat 64 off = _ from addr]
    exact read (2048 + atOffset + off) (by omega)
      (by change off + 8 ≤ 48 at inside; change 2048 + atOffset + off + 8 ≤ 2496; omega)
  have readL : ReadWindow ⟨ready.reg 29#5,48⟩ ready.mem := by rw [setup.left]; exact scratchWindow 288 (by decide) (by decide)
  have readR : ReadWindow ⟨ready.reg 30#5,48⟩ ready.mem := by rw [setup.right]; exact scratchWindow 240 (by decide) (by decide)
  have window (off : Nat) (fits : off + 48 ≤ 336) :
      (⟨s.reg 2#5 + BitVec.ofNat 64 off,48⟩ : Region).Valid ∧
      (∀ p, (⟨s.reg 2#5 + BitVec.ofNat 64 off,48⟩ : Region).Contains p →
        (scopeAt base initial).protected p) := by
    change (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 off)).Valid ∧
      (∀ p, (fieldRegion (s.reg 2#5 + BitVec.ofNat 64 off)).Contains p → (scopeAt base initial).protected p)
    rw [work_field_slice stack off]
    have bounded : 2048 + off + 48 ≤ (fullStack initial).bytes := by
      change 2048 + off + 48 ≤ 2496
      omega
    exact ⟨slice_valid _ _ _ stackValid bounded (by decide),
      fun p hp => .inr (.inl (slice_inside _ _ _ stackValid bounded (by decide) p hp))⟩
  have leftSlot : (⟨ready.reg 29#5,48⟩ : Region).Valid ∧
      (∀ p, (⟨ready.reg 29#5,48⟩ : Region).Contains p → (scopeAt base initial).protected p) := by
    rw [setup.left]
    exact window 288 (by decide)
  have rightSlot : (⟨ready.reg 30#5,48⟩ : Region).Valid ∧
      (∀ p, (⟨ready.reg 30#5,48⟩ : Region).Contains p → (scopeAt base initial).protected p) := by
    rw [setup.right]
    exact window 240 (by decide)
  obtain ⟨scanMachine,scanOut,scanRun,scanView,scanSystem,scanAgreement,scanRights⟩ :=
    retire_compare_ambient (tick := tick + firstEvents.length) readyPC setup.count align readyCode
      readL readR leftSlot.1 rightSlot.1 leftSlot.2 rightSlot.2 firstAgreement
      (live_wrapper_code readyCode valid firstAgreement) ram (board.of_system firstSystem) firstView
  have loopEffect := compare_loop ready setup.count 6 (by decide)
  have comparedMem : compared.mem = ready.mem := loopEffect.mem
  have comparedCode : ScheduledCode env riscvInstructions base compared :=
    code_after_child readyCode (fun j _ => congrArg (·.cells (base + BitVec.ofNat 64 j)) comparedMem)
  have comparedPC : compared.pc = base + 218#64 := by
    have loc : compared.pc = ready.pc + 26#64 := loopEffect.pc.trans (if_pos rfl)
    rw [loc,readyPC,BitVec.add_assoc]
    rfl
  have markerGrant : DataGrants compareMarker compared := by
    unfold compareMarker
    exact ⟨rfl,rfl,True.intro⟩
  obtain ⟨final,out,markerRun,finalView,markerSystem,finalAgreement,markerRights⟩ :=
    retire_fragment_ambient (tick := (tick + firstEvents.length) + scanEvents.length) marker_bytes.2.2 comparedPC
      align comparedCode (live_wrapper_code comparedCode valid scanAgreement) scanAgreement markerGrant
      ⟨rfl,rfl,True.intro⟩ (view_observations _ compared (show publicPath compareMarker [] = some [] by decide +kernel)) ram
      (board.of_system (firstSystem.trans scanSystem)) scanView
  obtain ⟨markFlag,markMemory,markPC,keeps⟩ := compare_phase_effect left right flag
  have reg (r : Reg) : out.reg r = (comparisonMarked s).reg r := by
    change out.reg r = (runDecoded compareMarker compared).reg r
    unfold CPU.reg
    rw [finalAgreement.registers]
  have next : out.pc = base + 226#64 := by
    rw [← finalAgreement.pc,show (runDecoded compareMarker compared).pc = _ from markPC,pc,BitVec.add_assoc]
    rfl
  refine ⟨final,out,MixedRun.aes first (MixedRun.aes scanRun ?_),finalView,firstSystem.trans (scanSystem.trans markerSystem),
    finalAgreement,(reg _).trans markFlag,next,?_,fun r held h => (reg r).trans (keeps r held h),?_⟩
  · simpa only [List.append_nil] using MixedRun.aes markerRun (MixedRun.nil _ _ _)
  · intro a held
    exact (finalAgreement.memory a held).symm.trans (congrArg (·.cells a) markMemory)
  · intro e found a inEvent
    rcases List.mem_append.mp found with h | h
    · exact firstRights e h a inEvent
    · exact (List.mem_append.mp h).elim (fun hs => scanRights e hs a inEvent) (fun hm => markerRights e hm a inEvent)

#print axioms compare_setup
#print axioms compare_phase_effect
#print axioms retire_comparison_phase

end Crypto.BlsG1InSubgroup.RISCV64
