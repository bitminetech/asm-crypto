import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64EncryptRegions
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.MixReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Reference (aes128Mix)

def mixDataRegion (s : CPU) : Region := planeRegion (s.reg 10#5)
def mixKeyRegion (s : CPU) : Region := planeRegion (s.reg 11#5)
def mixFrameRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 112

def mixScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨ codeBytes base p
  exclusive p := (mixFrameRegion s).Contains p ∨ (mixDataRegion s).Contains p

structure MixInvocation (base : BitVec 64) where
  cpu : CPU
  pc : cpu.pc = CtrRoutine.mix.address base
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  permissions : ScopedPermissions (mixScope base cpu) cpu.mem
  platform : CtrBoard base cpu (mixScope base cpu)
  stackAvailable : 112 ≤ (cpu.reg 2#5).toNat
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  dataValid : (mixDataRegion cpu).Valid
  keyValid : (mixKeyRegion cpu).Valid
  dataAligned : (cpu.reg 10#5).toNat % 8 = 0
  keyAligned : (cpu.reg 11#5).toNat % 8 = 0
  stackData : (mixFrameRegion cpu).Disjoint (mixDataRegion cpu)
  stackKey : (mixFrameRegion cpu).Disjoint (mixKeyRegion cpu)
  keyData : (mixKeyRegion cpu).Disjoint (mixDataRegion cpu)
  stackRead : ∀ p, (mixFrameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (mixFrameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (mixDataRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  dataWrite : ∀ p, (mixDataRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  keyRead : ∀ p, (mixKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  ownership : ∀ p, (mixScope base cpu).exclusive p → ¬(mixScope base cpu).shared p

def MixInvocation.Environment {base : BitVec 64} (call : MixInvocation base) :=
  CtrEnvironment (mixScope base call.cpu)

def MixInvocation.reference {base : BitVec 64} (call : MixInvocation base) (block : Fin 4) :=
  aes128Mix (blockInPlanes (mixPlanes call.cpu 10#5) block)
    (blockInPlanes (mixPlanes call.cpu 11#5) block) (mixColumnsEnabled call.cpu)

def mixUntouchedSaved (i : Fin 6) : Reg := BitVec.ofNat 5 (22 + i.val)

structure MixResult {base : BitVec 64} (call : MixInvocation base) (out : CPU) : Prop where
  link : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  saved : ∀ i : Fin 6, out.reg (mixSavedRegister i) = call.cpu.reg (mixSavedRegister i)
  untouched : ∀ i : Fin 6, out.reg (mixUntouchedSaved i) = call.cpu.reg (mixUntouchedSaved i)
  platform : ∀ r : Reg, r = 3#5 ∨ r = 4#5 → out.reg r = call.cpu.reg r
  blocks : ∀ block,
    blockInPlanes (fun i => out.mem.read64 (mixLaneAddress (call.cpu.reg 10#5) i)) block = call.reference block
  frame : ∀ p, (mixScope base call.cpu).protected p → ¬(mixFrameRegion call.cpu).Contains p →
    ¬(mixDataRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem mix_stack_valid {base : BitVec 64} (call : MixInvocation base) :
    (mixFrameRegion call.cpu).Valid :=
  stackRegion_valid _ _ call.stackAvailable

private theorem mix_grants {base : BitVec 64} (call : MixInvocation base) : MixPermissions call.cpu := by
  let s := call.cpu
  have aligned : (mixFrameRegion s).base.toNat % 8 = 0 := by
    have h := stackRegion_aligned (s.reg 2#5) 112 call.stackAligned (by decide) call.stackAvailable
    change (stackRegion (s.reg 2#5) 112).base.toNat % 8 = 0
    omega
  constructor <;> intro i <;> have bound := i.isLt
  · exact word_region_read s (mixFrameRegion s) (mix_stack_valid call) call.stackRead (64 + 8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · exact word_region_write s (mixFrameRegion s) (mix_stack_valid call) call.stackWrite (64 + 8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · exact word_region_read s (mixDataRegion s) call.dataValid call.dataRead (8 * i.val)
      (by change _ ≤ 64; omega) call.dataAligned (by omega)
  · exact word_region_write s (mixDataRegion s) call.dataValid call.dataWrite (8 * i.val)
      (by change _ ≤ 64; omega) call.dataAligned (by omega)
  · exact word_region_read s (mixKeyRegion s) call.keyValid call.keyRead (8 * i.val)
      (by change _ ≤ 64; omega) call.keyAligned (by omega)
  · exact word_region_read s (mixFrameRegion s) (mix_stack_valid call) call.stackRead (8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · exact word_region_write s (mixFrameRegion s) (mix_stack_valid call) call.stackWrite (8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)

private def mixFragments : List (List Op) :=
  [mixSaveCode, mixMasksCode ++ [mixClearIndex], shiftRowsCode, [mixColumnGate 0x3a#64],
    rotateOneCode ++ rotateTwoCode, mixRowStore true, mixRowStore false, mixRowLatch,
    [mixColumnGate 0x70#64], mixColumnCode, [mixKeyReset], mixKeyBody false, mixKeyLatch false,
    mixRestoreCode]

set_option maxRecDepth 8192 in
private theorem mix_fragments_keep_saved (i : Fin 6) :
    mixFragments.all (fun code => code.all (fun op => decide (op.registerTarget ≠ some (mixUntouchedSaved i)))) = true := by
  fin_cases i <;> decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem mix_untouched_saved (s : CPU) (i : Fin 6) :
    (executeMix s).reg (mixUntouchedSaved i) = s.reg (mixUntouchedSaved i) := by
  let r := mixUntouchedSaved i
  have fragment (code : List Op) (present : code ∈ mixFragments) (s : CPU) :
      (runDecoded code s).reg r = s.reg r := by
    apply run_keeps_register
    intro op member
    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp (mix_fragments_keep_saved i) code present) op member)
  have single (op : Op) (present : [op] ∈ mixFragments) (s : CPU) :
      (op.step s).reg r = s.reg r :=
    op.keeps_register s r (of_decide_eq_true
      (List.all_eq_true.mp (List.all_eq_true.mp (mix_fragments_keep_saved i) [op] present) op (by simp)))
  have row (s : CPU) : (runMixRowCycle s).reg r = s.reg r := by
    unfold runMixRowCycle runMixRow mixRowStage mixRowSelect mixRowShift rotateColumns
    rw [fragment mixRowLatch (by simp [mixFragments]), fragment (mixRowStore false) (by simp [mixFragments])]
    split
    · exact (single (mixColumnGate 0x3a#64) (by simp [mixFragments]) _).trans
        (fragment shiftRowsCode (by simp [mixFragments]) _)
    · exact (fragment (mixRowStore true) (by simp [mixFragments]) _).trans
        ((fragment (rotateOneCode ++ rotateTwoCode) (by simp [mixFragments]) _).trans
          ((single (mixColumnGate 0x3a#64) (by simp [mixFragments]) _).trans
            (fragment shiftRowsCode (by simp [mixFragments]) _)))
  have rows (s : CPU) (n : Nat) : (runMixRows s n).reg r = s.reg r := by
    induction n with
    | zero => rfl
    | succ n ih => exact (row (runMixRows s n)).trans ih
  have columns (s : CPU) : (selectMixColumns s).reg r = s.reg r := by
    unfold selectMixColumns
    split
    · exact (fragment mixColumnCode (by simp [mixFragments]) _).trans
        (single (mixColumnGate 0x70#64) (by simp [mixFragments]) _)
    · exact single (mixColumnGate 0x70#64) (by simp [mixFragments]) _
  have keys (s : CPU) (n : Nat) : (runKeyLoop s false n).reg r = s.reg r := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [runKeyLoop, runMixKeyCycle, fragment (mixKeyLatch false) (by simp [mixFragments]),
        fragment (mixKeyBody false) (by simp [mixFragments]), ih]
  unfold executeMix mixBody runMixKey
  rw [fragment mixRestoreCode (by simp [mixFragments]), keys]
  unfold mixBeforeKey
  rw [single mixKeyReset (by simp [mixFragments]), columns, rows]
  unfold mixEnter runMixMaskSetup
  rw [fragment (mixMasksCode ++ [mixClearIndex]) (by simp [mixFragments]),
    fragment mixSaveCode (by simp [mixFragments])]

attribute [local irreducible] executeMix

set_option maxRecDepth 8192 in
theorem mix_scheduled {base : BitVec 64} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (mixEvents call.cpu) out ∧
      (mixEvents call.cpu).length ≤ 530 ∧ MixResult call out ∧
      ∀ e ∈ mixEvents call.cpu, ∀ a ∈ e, CallAccess (mixScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  have access := mix_separation_of_regions s call.stackAvailable call.dataValid call.keyValid
    call.stackData call.stackKey call.keyData
  obtain ⟨native, count⟩ := mix_leaf_observed base s call.pc access (mix_grants call) call.code call.executable
  obtain ⟨planes, stack, ret, _, data, saved, frame⟩ := mix_leaf_effect s access
  obtain ⟨out, executed, same, allowed⟩ := native.scheduled_borrowed call.permissions env
    (fun _ here => .inl (.inr here))
  have reg (r : Reg) : out.reg r = (executeMix s).reg r := by unfold CPU.reg; rw [same.registers]
  refine ⟨out, executed, count, ⟨same.pc.symm.trans (ret.trans (aligned_link _ call.link)), (reg _).trans stack,
    fun i => (reg _).trans (saved i), fun i => (reg _).trans (mix_untouched_saved s i),
    fun r h => (reg _).trans (native.keeps_platform_register call.code r h), ?_, ?_⟩, allowed⟩
  · have read : (fun i => out.mem.read64 (mixLaneAddress (s.reg 10#5) i)) = mixPlanes (executeMix s) 10#5 := by
      funext i
      unfold mixPlanes
      rw [data]
      apply read64_eq_of_cells
      intro j
      exact (same.memory _ (.inr (.inr (plane_region_byte _ call.dataValid i j)))).symm
    intro b
    rw [read, planes]
    exact mix_round_reference _ _ _ _
  · intro p owned stackAway dataAway
    exact (same.memory p owned).symm.trans (frame p (caller_outside_delta _ call.dataValid p dataAway)
      (caller_outside_delta _ (mix_stack_valid call) p stackAway))

private theorem mix_held_code {base : BitVec 64} (call : MixInvocation base) :
    ∀ p, codeBytes base p → (mixScope base call.cpu).protected p :=
  fun _ here => .inl (.inr here)

private theorem mix_sail_execution {base : BitVec 64} (call : MixInvocation base)
    (env : call.Environment) {events : List (List Access)} {out : CPU}
    (run : CtrScheduledRun base env.schedule 0 call.cpu events out)
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (mixScope base call.cpu) (memoryEvent a)) :
    call.platform.SystemExecution env events out :=
  call.platform.execute_preserves_system call.code run (mix_held_code call) rights

def mixSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := MixInvocation
  Environment := MixInvocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => mixScope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := MixResult
  stepBound _ := 530
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.SystemExecution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.SystemExecution env events out
  samePublic a b := PublicFlow mixPublicRegisters a.cpu b.cpu

namespace aes128_mix

def requirements : Stateless.Requirements := mixSpecification.requirements

theorem equal : Stateless.Equal requirements := by
  refine mixSpecification.equal ?_ ?_ (fun _ => instructionUnits) ?_
  · intro base call env
    obtain ⟨out, ran, bound, result, rights⟩ := mix_scheduled call env
    refine ⟨out, _, ⟨ran, mix_sail_execution call env ran rights⟩, bound, result, ?_⟩
    intro e present access selected
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp selected
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨outA, runA, _, _, rightsA⟩ := mix_scheduled a envA
    obtain ⟨outB, runB, _, _, rightsB⟩ := mix_scheduled b envB
    have sailA := mix_sail_execution a envA runA rightsA
    have sailB := mix_sail_execution b envB runB rightsB
    have equalTrace := mix_leaf_public_trace same
    rw [← equalTrace] at runB sailB
    exact ⟨outA, outB, mixEvents a.cpu, profile.traceCost (mixEvents a.cpu),
      ⟨runA.costed profile, sailA⟩, ⟨runB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.RISCV64
