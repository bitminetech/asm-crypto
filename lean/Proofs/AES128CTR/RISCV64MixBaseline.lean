import Proofs.AES128CTR.RISCV64LeafGeometry
import Proofs.AES128CTR.RISCV64MixCall
import Proofs.AES128CTR.RISCV64WordRegions
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.AES128CTR.RISCV64Schedule
import Proofs.AES128CTR.RISCV64SailImages
import Proofs.AES128CTR.MixReference
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.AES128CTR.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Access Reg BorrowAgreement memoryEvent)
open Crypto.HMACSHA256 (BorrowedNative stackRegion stackRegion_valid stackRegion_aligned)
open Crypto.HMACSHA256.RISCV64 (within_scope aligned_link)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.Reference (aes128Mix)
open Crypto.BlsFp6Mul.RISCV64 (restrictMem restricted_scope restricted_exec restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.Keccak256 (byteLength)

def mixDataRegion (s : CPU) : Region := planeRegion (s.reg 10#5)
def mixKeyRegion (s : CPU) : Region := planeRegion (s.reg 11#5)
def mixFrameRegion (s : CPU) : Region := stackRegion (s.reg 2#5) 112

def mixSelectorRegion (s : CPU) : Region := ⟨s.reg 12#5, 8⟩

def mixScope (base : BitVec 64) (s : CPU) : BorrowScope where
  shared p := (mixKeyRegion s).Contains p ∨ (mixSelectorRegion s).Contains p ∨ codeBytes base p
  exclusive p := (mixFrameRegion s).Contains p ∨ (mixDataRegion s).Contains p

structure MixInvocation (base : BitVec 64) where
  cpu : CPU
  pc : cpu.pc = CtrRoutine.mix.address base
  link : (cpu.reg 1#5).toNat % 2 = 0
  code : CtrCodeLoaded base cpu.mem
  executable : CodeExecutable base cpu
  selectorValid : (mixSelectorRegion cpu).Valid
  selectorAligned : (cpu.reg 12#5).toNat % 8 = 0
  selectorRead : ∀ p, (mixSelectorRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  returnOutside : ¬(⟨CtrRoutine.mix.address base, byteLength mixInstructions⟩ : Region).Contains (cpu.reg 1#5)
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
    (blockInPlanes (mixPlanes call.cpu 11#5) block) (mixSelector call.cpu != 0#64)

def mixUntouchedSaved (i : Fin 6) : Reg := BitVec.ofNat 5 (22 + i.val)

structure MixResult {base : BitVec 64} (call : MixInvocation base) (out : CPU) : Prop where
  status : out.reg 10#5 = 0#64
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

set_option maxHeartbeats 1500000 in
private theorem mix_grants {base : BitVec 64} (call : MixInvocation base) (m : Arm64.Memory)
    (stackRead : ∀ p, (mixFrameRegion call.cpu).Contains p → m.canRead p 1 = true)
    (stackWrite : ∀ p, (mixFrameRegion call.cpu).Contains p → m.canWrite p 1 = true)
    (dataRead : ∀ p, (mixDataRegion call.cpu).Contains p → m.canRead p 1 = true)
    (dataWrite : ∀ p, (mixDataRegion call.cpu).Contains p → m.canWrite p 1 = true)
    (keyRead : ∀ p, (mixKeyRegion call.cpu).Contains p → m.canRead p 1 = true) :
    MixPermissions (mixSelected (call.cpu.write m)) := by
  let s := call.cpu.write m
  have aligned : (mixFrameRegion s).base.toNat % 8 = 0 := by
    have h := stackRegion_aligned (s.reg 2#5) 112 call.stackAligned (by decide) call.stackAvailable
    change (stackRegion (s.reg 2#5) 112).base.toNat % 8 = 0
    omega
  have mix_stack_selected : mixStack (mixSelected s) = mixStack s := by
    unfold mixStack
    rw [mix_selected_reg _ 2#5 (by decide)]
  constructor <;> intro i <;> have bound := i.isLt
  · rw [mix_stack_selected]
    exact word_region_read s (mixFrameRegion s) (mix_stack_valid call) stackRead (64 + 8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · rw [mix_stack_selected]
    exact word_region_write s (mixFrameRegion s) (mix_stack_valid call) stackWrite (64 + 8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · rw [mix_selected_reg _ 10#5 (by decide)]
    exact word_region_read s (mixDataRegion s) call.dataValid dataRead (8 * i.val)
      (by change _ ≤ 64; omega) call.dataAligned (by omega)
  · rw [mix_selected_reg _ 10#5 (by decide)]
    exact word_region_write s (mixDataRegion s) call.dataValid dataWrite (8 * i.val)
      (by change _ ≤ 64; omega) call.dataAligned (by omega)
  · rw [mix_selected_reg _ 11#5 (by decide)]
    exact word_region_read s (mixKeyRegion s) call.keyValid keyRead (8 * i.val)
      (by change _ ≤ 64; omega) call.keyAligned (by omega)
  · rw [mix_stack_selected]
    exact word_region_read s (mixFrameRegion s) (mix_stack_valid call) stackRead (8 * i.val)
      (by change _ ≤ 112; omega) aligned (by omega)
  · rw [mix_stack_selected]
    exact word_region_write s (mixFrameRegion s) (mix_stack_valid call) stackWrite (8 * i.val)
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

private theorem mix_selector_grant {base : BitVec 64} (c : MixInvocation base) (m : Arm64.Memory)
    (read : ∀ p, (mixSelectorRegion c.cpu).Contains p → m.canRead p 1 = true) :
    (Access.read (c.cpu.reg 12#5) .double).permitted m = true := by
  simpa only [mixSelectorRegion, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
    word_region_read (c.cpu.write m) (mixSelectorRegion c.cpu) c.selectorValid read 0
      (by change 0 + 8 ≤ 8; decide) c.selectorAligned (by decide)

private theorem mix_separation {base : BitVec 64} (c : MixInvocation base) (m : Arm64.Memory) :
    MixLeafAccess (mixSelected (c.cpu.write m)) := by
  let v := mixSelected (c.cpu.write m)
  have stack : mixFrameRegion v = mixFrameRegion c.cpu := by unfold mixFrameRegion; rw [mix_selected_reg _ _ (by decide)]; rfl
  have data : mixDataRegion v = mixDataRegion c.cpu := by unfold mixDataRegion; rw [mix_selected_reg _ _ (by decide)]; rfl
  have key : mixKeyRegion v = mixKeyRegion c.cpu := by unfold mixKeyRegion; rw [mix_selected_reg _ _ (by decide)]; rfl
  apply mix_separation_of_regions v (by rw [mix_selected_reg _ _ (by decide)]; exact c.stackAvailable)
  · change (mixDataRegion v).Valid; rw [data]; exact c.dataValid
  · change (mixKeyRegion v).Valid; rw [key]; exact c.keyValid
  · change (mixFrameRegion v).Disjoint (mixDataRegion v); rw [stack, data]; exact c.stackData
  · change (mixFrameRegion v).Disjoint (mixKeyRegion v); rw [stack, key]; exact c.stackKey
  · change (mixKeyRegion v).Disjoint (mixDataRegion v); rw [key, data]; exact c.keyData

private theorem mix_owned {base : BitVec 64} (c : MixInvocation base) :
    ∀ e ∈ mixCallEvents c.cpu, ∀ a ∈ e, CallAccess (mixScope base c.cpu) (memoryEvent a) := by
  let scope := mixScope base c.cpu
  let m := restrictMem scope c.cpu.mem
  let v := c.cpu.write m
  have executable : CodeExecutable base v := by
    intro r
    refine ⟨(c.executable r).align, ?_⟩
    change (restrictMem scope c.cpu.mem).canExec (r.address base) (byteLength r.bytes) = true
    have held (i : Nat) (hi : i < byteLength r.bytes) :
        scope.protected (r.address base + BitVec.ofNat 64 i) := .inl (.inr (.inr ⟨r, i, by omega, rfl⟩))
    rw [restricted_exec held]
    exact (c.executable r).executable
  have loaded : CtrCodeLoaded base v.mem := by
    refine ⟨?_, ?_⟩
    · intro r i hi
      exact (congrArg UInt8.ofBitVec (restricted_read8 scope c.cpu.mem _)).trans (c.code.bytes r i hi)
    · intro r i hi
      have ex := Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _ |>.mp (executable r).executable i hi
      change (v.mem.perm _).x = true at ex
      simp [ex]
  have grants := mix_grants c m
    (fun p h => restrict_byte_read (.inr (.inl h)) (c.stackRead p h))
    (fun p h => restrict_byte_write (.inl h) (c.stackWrite p h))
    (fun p h => restrict_byte_read (.inr (.inr h)) (c.dataRead p h))
    (fun p h => restrict_byte_write (.inr h) (c.dataWrite p h))
    (fun p h => restrict_byte_read (.inl (.inl h)) (c.keyRead p h))
  have read := mix_selector_grant c m (fun p h => restrict_byte_read (.inl (.inr (.inl h))) (c.selectorRead p h))
  have native := (mix_call_observed base v c.pc read (mix_separation c m) grants loaded executable).1
  have rights := native.borrowed_accesses (restricted_scope scope c.cpu.mem)
  rw [mix_call_public_trace (s := v) (t := c.cpu) ⟨rfl, fun _ _ => rfl⟩ (restricted_read64 scope c.cpu.mem _)] at rights
  exact rights

attribute [local irreducible] executeMix

set_option maxRecDepth 8192 in
set_option maxHeartbeats 5000000 in
theorem mix_scheduled {base : BitVec 64} (call : MixInvocation base) (env : call.Environment) :
    ∃ out, CtrScheduledRun base env.schedule 0 call.cpu (mixCallEvents call.cpu) out ∧
      (mixCallEvents call.cpu).length ≤ 532 ∧ MixResult call out ∧
      ∀ e ∈ mixCallEvents call.cpu, ∀ a ∈ e, CallAccess (mixScope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  let z := mixSelected s
  have access := mix_separation call s.mem
  have grants := mix_grants call s.mem call.stackRead call.stackWrite call.dataRead call.dataWrite call.keyRead
  obtain ⟨native, count⟩ := mix_call_observed base s call.pc (mix_selector_grant call s.mem call.selectorRead)
    (show MixLeafAccess z from access) (show MixPermissions z from grants) call.code call.executable
  obtain ⟨planes, stack, ret, _, status, saved, frame⟩ := mix_leaf_effect z access
  have allowed := mix_owned call
  obtain ⟨out, executed, same⟩ := native.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (allowed e he a ha))
    (fun r i fit => .inl (.inr (.inr ⟨r, i, by omega, rfl⟩)))
  have reg (r : Reg) : out.reg r = (executeMixCall s).reg r := by unfold CPU.reg; rw [same.registers]
  have data : z.reg 10#5 = s.reg 10#5 := mix_selected_reg _ _ (by decide)
  have key : z.reg 11#5 = s.reg 11#5 := mix_selected_reg _ _ (by decide)
  have sp : z.reg 2#5 = s.reg 2#5 := mix_selected_reg _ _ (by decide)
  have link : z.reg 1#5 = s.reg 1#5 := mix_selected_reg _ _ (by decide)
  have other (r : Reg) (h : r ≠ 12#5) : z.reg r = s.reg r := mix_selected_reg _ _ h
  refine ⟨out, executed, count, ⟨(reg _).trans status, same.pc.symm.trans (ret.trans (by rw [link]; exact aligned_link _ call.link)),
    (reg _).trans (stack.trans sp), ?_, ?_,
    fun r h => (reg _).trans (native.keeps_platform_register call.code r h), ?_, ?_⟩, allowed⟩
  · intro i
    exact (reg _).trans ((saved i).trans (other _ (by fin_cases i <;> decide)))
  · intro i
    exact (reg _).trans ((mix_untouched_saved z i).trans (other _ (by fin_cases i <;> decide)))
  · have read : (fun i => out.mem.read64 (mixLaneAddress (s.reg 10#5) i)) =
        (fun i => (executeMix z).mem.read64 (mixLaneAddress (s.reg 10#5) i)) := by
      funext i
      apply read64_eq_of_cells
      intro j
      exact (same.memory _ (.inr (.inr (plane_region_byte _ call.dataValid i j)))).symm
    rw [data, show mixPlanes z 10#5 = mixPlanes s 10#5 by unfold mixPlanes; rw [data]; rfl,
      show mixPlanes z 11#5 = mixPlanes s 11#5 by unfold mixPlanes; rw [key]; rfl, mix_selected_mode] at planes
    intro b
    rw [read, planes]
    exact mix_round_reference _ _ _ _
  · intro p owned stackAway dataAway
    apply (same.memory p owned).symm.trans
    apply frame p
    · rw [data]
      exact caller_outside_delta _ call.dataValid p dataAway
    · unfold mixStack
      rw [sp]
      exact caller_outside_delta _ (mix_stack_valid call) p stackAway

private theorem mix_held_code {base : BitVec 64} (call : MixInvocation base) :
    ∀ p, codeBytes base p → (mixScope base call.cpu).protected p :=
  fun _ here => .inl (.inr (.inr here))

theorem mix_sail_execution {base : BitVec 64} (call : MixInvocation base)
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
  stepBound _ := 532
  scheduled := fun {base} call env events out => CtrScheduledRun base env.schedule 0 call.cpu events out ∧
    call.platform.SystemExecution env events out
  costed := fun {base} call env profile events out cost => CtrCostedRun base profile env.schedule 0 call.cpu events out cost ∧
    call.platform.SystemExecution env events out
  samePublic a b := PublicFlow mixPublicRegisters a.cpu b.cpu ∧ mixSelector a.cpu = mixSelector b.cpu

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
    have equalTrace := mix_call_public_trace same.1 same.2
    rw [← equalTrace] at runB sailB
    exact ⟨outA, outB, mixCallEvents a.cpu, profile.traceCost (mixCallEvents a.cpu),
      ⟨runA.costed profile, sailA⟩, ⟨runB.costed profile, sailB⟩⟩
  · intro base call env profile events out cost run
    exact ⟨run.1.erase, run.2⟩

#print axioms equal

end aes128_mix
end Crypto.AES128CTR.RISCV64
