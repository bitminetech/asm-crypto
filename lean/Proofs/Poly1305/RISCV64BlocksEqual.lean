import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.RISCV64.Generated.SailPoly1305BlocksDecode
import Proofs.Poly1305.RISCV64BlocksTrace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.Poly1305.Key

namespace Crypto.Poly1305.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.Keccak256 (byteLength)

def blocksStateRegion (s : CPU) : Region := ⟨s.reg 10#5, 64⟩
def blocksAccumulatorRegion (s : CPU) : Region := ⟨s.reg 10#5, 24⟩
def blocksDataRegion (s : CPU) : Region := ⟨s.reg 11#5, remaining s⟩
def blocksStackRegion (s : CPU) : Region := ⟨stackFloor s, 32⟩
def blocksCodeRegion (base : Addr) : Region := ⟨base, byteLength blocksInstructions⟩

def blocksScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (blocksDataRegion s).Contains p ∨ (blocksCodeRegion base).Contains p
  exclusive p := (blocksStateRegion s).Contains p ∨ (blocksStackRegion s).Contains p

structure BlocksInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded blocksInstructions base cpu
  baseAligned : base.toNat % 2 = 0
  executable : cpu.mem.canExec base (byteLength blocksInstructions) = true
  alignedStack : (cpu.reg 2#5).toNat % 16 = 0
  alignedState : (blocksStateRegion cpu).base.toNat % 8 = 0
  alignedSource : (blocksDataRegion cpu).base.toNat % 8 = 0
  alignedReturn : (cpu.reg 1#5).toNat % 2 = 0
  stateExtent : (blocksStateRegion cpu).Valid
  dataExtent : (blocksDataRegion cpu).Valid
  stackExtent : (blocksStackRegion cpu).Valid
  codeExtent : (blocksCodeRegion base).Valid
  stateData : (blocksStateRegion cpu).Disjoint (blocksDataRegion cpu)
  stateStack : (blocksStateRegion cpu).Disjoint (blocksStackRegion cpu)
  stateCode : (blocksStateRegion cpu).Disjoint (blocksCodeRegion base)
  stackData : (blocksStackRegion cpu).Disjoint (blocksDataRegion cpu)
  stackCode : (blocksStackRegion cpu).Disjoint (blocksCodeRegion base)
  stateRead : ∀ p, (blocksStateRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stateWrite : ∀ p, (blocksAccumulatorRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  dataRead : ∀ p, (blocksDataRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackRead : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWrite : ∀ p, (blocksStackRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  permissions : ScopedPermissions (blocksScope base cpu) cpu.mem
  pad : Bool
  padBit : cpu.reg 13#5 = BitVec.ofNat 64 pad.toNat
  reduced : stateAccumulator cpu.mem (blocksStateRegion cpu).base < 4 * radix ^ 2 + radix
  lowKey : limb cpu 3 = clampLow (limb cpu 3)
  highKey : limb cpu 4 = clampHigh (limb cpu 4)
  keyScale : (limb cpu 5).toNat = (limb cpu 4).toNat + (limb cpu 4).toNat / 4

structure BlocksInvocation.Environment {base : Addr} (call : BlocksInvocation base) where
  schedule : MemorySchedule (blocksScope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (blocksScope base call.cpu) (event tick s)

private theorem BlocksInvocation.accExtent {base : Word} (call : BlocksInvocation base) :
    (blocksAccumulatorRegion call.cpu).Valid := by
  have state := call.stateExtent
  change (call.cpu.reg 10#5).toNat + 64 ≤ 2 ^ 64 at state
  change (call.cpu.reg 10#5).toNat + 24 ≤ 2 ^ 64
  omega

private theorem BlocksInvocation.entry {base : Word} (call : BlocksInvocation base) : BlocksEntry call.cpu call.pad := by
  refine ⟨?_, ?_, call.padBit, call.reduced, ?_, ?_, ?_, call.keyScale⟩
  · intro i hi a b eq
    have withinState : (blocksStateRegion call.cpu).Contains
        (call.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i) + BitVec.ofNat 64 a.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ call.stateExtent
      change 8 * i + a.val < 64
      have := a.isLt
      omega
    have withinStack : (blocksStackRegion call.cpu).Contains (stackFloor call.cpu + 16#64 + BitVec.ofNat 64 b.val) := by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      apply caller_region_contains_offset _ call.stackExtent
      change 16 + b.val < 32
      have := b.isLt
      omega
    exact call.stateStack _ ⟨withinState, eq.symm ▸ withinStack⟩
  · intro i hi
    apply Nat.le_trans (show 24 ≤ 32 by decide)
    apply caller_outside_delta (blocksStackRegion call.cpu) call.stackExtent
    intro hit
    exact call.stackData _ ⟨hit, caller_region_contains_offset _ call.dataExtent _ hi⟩
  · rw [call.lowKey]
    exact clampLow_lt _
  · rw [call.highKey]
    exact clampHigh_lt _
  · rw [call.highKey]
    exact clampHigh_divisible _

private theorem BlocksInvocation.grants {base : Word} (call : BlocksInvocation base) : BlocksGrants call.cpu := by
  refine ⟨aligned_stack _ call.alignedStack, call.alignedState, call.alignedSource, ?_, ?_,
    caller_region_read _ _ call.dataExtent call.dataRead, ?_, ?_⟩
  · intro i w hi
    exact caller_region_read _ _ call.stackExtent call.stackRead i w (by change i + w ≤ 32; omega)
  · intro i w hi
    exact caller_region_write _ _ call.stackExtent call.stackWrite i w (by change i + w ≤ 32; omega)
  · intro i hi
    exact caller_region_read _ _ call.stateExtent call.stateRead (8 * i) 8 (by change 8 * i + 8 ≤ 64; omega)
  · intro i hi
    exact caller_region_write _ _ call.accExtent call.stateWrite (8 * i) 8
      (by change 8 * i + 8 ≤ 24; omega)

def blocksClobbered : List Reg := [2#5, 5#5, 6#5, 7#5, 11#5, 12#5, 13#5, 14#5, 15#5, 16#5, 17#5,
  28#5, 29#5, 30#5, 31#5]

private def clobbersAllowed (op : Op) : Bool :=
  match op.target with
  | none => true
  | some r => blocksClobbered.contains r

private theorem copies_are_local (n : Nat) : (tailCopyCode n).all clobbersAllowed = true := by
  have localCopy : copyTailByte.all clobbersAllowed = true := by decide +kernel
  induction n with
  | zero => rfl
  | succ n ih => simp [tailCopyCode, ih, localCopy]

private theorem cycle_is_local (n : Nat) : (blockCycle n).all clobbersAllowed = true := by
  have guard : blocksGuard.all clobbersAllowed = true := by decide +kernel
  have clear : clearTail.all clobbersAllowed = true := by decide +kernel
  have select : selectTail.all clobbersAllowed = true := by decide +kernel
  have math : (blockInput ++ (blockAdd ++ blockMultiply ++ blockFold) ++ [repeatBlocks]).all clobbersAllowed = true := by decide +kernel
  simp only [blockCycle, cycleSetup, List.all_append, guard, clear, select, List.append_assoc,
    Bool.true_and, Bool.and_assoc] at math ⊢
  rw [math, Bool.and_true]
  split
  · simp [prepareTailCode, clear, select, copies_are_local]
  · rfl

private theorem loop_is_local (n : Nat) : (blockLoop n).all clobbersAllowed = true := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      rfl
    · rw [blockLoop, if_neg empty, List.all_append, cycle_is_local, ih (n - 16) (by omega)]
      rfl

private theorem path_is_local (n : Nat) : (blocksPath n).all clobbersAllowed = true := by
  have entry : blocksEnter.all clobbersAllowed = true := by decide +kernel
  have exit : blocksLeave.all clobbersAllowed = true := by decide +kernel
  simp [blocksPath, entry, exit, loop_is_local]

theorem blocks_replay_keeps {base : Word} {s out : CPU} {n : Nat} {events : List (List Access)}
    (replay : Replay blocksInstructions base s (blocksPath n) events out)
    (r : Reg) (preserved : r ∉ blocksClobbered) : out.reg r = s.reg r := by
  apply replay.keeps_register r
  intro op present eq
  have granted := List.all_eq_true.mp (path_is_local n) op present
  change (match op.target with | none => true | some r => blocksClobbered.contains r) = true at granted
  rw [eq] at granted
  exact preserved (List.contains_iff_mem.mp granted)

private theorem copy_length (n : Nat) : (tailCopyCode n).length = 6 * n := by
  have step : copyTailByte.length = 6 := by decide
  induction n with
  | zero => rfl
  | succ n ih => simp [tailCopyCode, ih, step, Nat.mul_succ]

private theorem cycle_length (n : Nat) : (blockCycle n).length ≤ 160 := by
  have guard : blocksGuard.length = 3 := by decide
  have input : blockInput.length = 4 := by decide
  have add : blockAdd.length = 10 := by decide
  have mul : blockMultiply.length = 25 := by decide
  have fold : blockFold.length = 9 := by decide
  have clear : clearTail.length = 3 := by decide
  have select : selectTail.length = 2 := by decide
  unfold blockCycle cycleSetup
  simp only [List.length_append, guard, input, add, mul, fold, List.length_singleton]
  split
  · simp only [prepareTailCode, List.length_append, copy_length, clear, select]
    omega
  · simp

private theorem loop_length (n : Nat) : (blockLoop n).length ≤ 160 * n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases empty : n = 0
    · rw [blockLoop, if_pos empty]
      exact Nat.zero_le _
    · rw [blockLoop, if_neg empty, List.length_append]
      have one := cycle_length n
      have rest := ih (n - 16) (by omega)
      omega

def blocksStepBound (s : CPU) : Nat := 160 * remaining s + 14

theorem blocks_path_length (s : CPU) : (blocksPath (remaining s)).length ≤ blocksStepBound s := by
  have entry : blocksEnter.length = 8 := by decide +kernel
  have exit : blocksLeave.length = 6 := by decide +kernel
  have loop := loop_length (remaining s)
  simp only [blocksPath, blocksStepBound, List.length_append, entry, exit]
  omega

def nativeAccumulator {base : Word} (call : BlocksInvocation base) (out : CPU) : Nat :=
  stateAccumulator out.mem (blocksStateRegion call.cpu).base

structure BlocksResult {base : Word} (call : BlocksInvocation base) (out : CPU) : Prop where
  reference : nativeAccumulator call out % modulus =
    absorb (packWords (limb call.cpu 3) (limb call.cpu 4)) (nativeAccumulator call call.cpu)
      (paddedBlocks (messageAt call.cpu.mem (blocksDataRegion call.cpu).base (remaining call.cpu)) call.pad) % modulus
  reduced : nativeAccumulator call out < 4 * radix ^ 2 + radix
  returns : out.pc = call.cpu.reg 1#5
  stack : out.reg 2#5 = call.cpu.reg 2#5
  abi : ∀ r, r ∉ blocksClobbered → out.reg r = call.cpu.reg r
  unchanged : ∀ p, (blocksScope base call.cpu).protected p → ¬(blocksStackRegion call.cpu).Contains p →
    ¬(blocksAccumulatorRegion call.cpu).Contains p → out.mem.cells p = call.cpu.mem.cells p

private theorem scheduled_blocks {base : Word} (call : BlocksInvocation base) (env : call.Environment) :
    ∃ out events, BlocksReplay base call.cpu (blocksPath (remaining call.cpu)) events (execute (blocksPath (remaining call.cpu)) call.cpu) ∧
      ScheduledExecution blocksInstructions base env.schedule 0 call.cpu (blocksPath (remaining call.cpu)) events out ∧
      events.length ≤ blocksStepBound call.cpu ∧ BlocksResult call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (blocksScope base call.cpu) (memoryEvent a) := by
  obtain ⟨events, replay⟩ := blocks_replay call.cpu call.pad call.pc call.code
    ⟨call.baseAligned, call.executable⟩ call.entry call.grants
  have owned := replay.borrowed_accesses call.permissions
  have codeBorrowed (i : Nat) (fits : i < byteLength blocksInstructions) :
      (blocksScope base call.cpu).protected (base + BitVec.ofNat 64 i) :=
    .inl (.inr (caller_region_contains_offset _ call.codeExtent i fits))
  obtain ⟨out, native, same⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e present a seen => within_scope (owned e present a seen)) codeBorrowed
  let final := execute (blocksPath (remaining call.cpu)) call.cpu
  have serial := run_blocks call.cpu call.pad call.entry
  have registers : final.regs = out.regs := same.registers
  have register (r : Reg) : out.reg r = final.reg r := by
    simp [CPU.reg, registers]
  have accumulator : nativeAccumulator call out = nativeAccumulator call final := by
    unfold nativeAccumulator stateAccumulator
    have word (i : Nat) (hi : i < 3) : out.mem.read64 (call.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i)) =
        final.mem.read64 (call.cpu.reg 10#5 + BitVec.ofNat 64 (8 * i)) := by
      apply read64_eq_of_cells
      intro j
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact (same.memory _ (.inr (.inl (caller_region_contains_offset _ call.stateExtent _ (by
        change 8 * i + j.val < 64
        have := j.isLt
        omega))))).symm
    have zero : out.mem.read64 (call.cpu.reg 10#5) = final.mem.read64 (call.cpu.reg 10#5) := by
      simpa using word 0 (by decide)
    rw [show (blocksStateRegion call.cpu).base = call.cpu.reg 10#5 from rfl, zero, word 1 (by decide), word 2 (by decide)]
  refine ⟨out, events, replay, native, replay.event_count.trans_le (blocks_path_length _),
    ⟨by rw [accumulator]; exact serial.reference, by rw [accumulator]; exact serial.reduced,
      ?_, (register _).trans serial.stack, ?_, ?_⟩, owned⟩
  · exact same.pc.symm.trans (serial.returns.trans (align_link _ call.alignedReturn))
  · intro r kept
    apply (register _).trans (replay.keeps_register r ?_)
    intro op present destination
    have granted := List.all_eq_true.mp (path_is_local _) op present
    unfold clobbersAllowed at granted
    rw [destination] at granted
    exact kept (List.contains_iff_mem.mp granted)
  · intro p held outsideStack outsideAcc
    exact (same.memory _ held).symm.trans (serial.frame p
      (Nat.le_trans (by decide : 24 ≤ 32) (caller_outside_delta _ call.stackExtent p outsideStack))
      (caller_outside_delta _ call.accExtent p outsideAcc))

def blocksSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := BlocksInvocation
  Environment := BlocksInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => blocksScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := BlocksResult
  stepBound := fun c => blocksStepBound c.cpu
  scheduled := fun {base} c env events out =>
    ScheduledExecution blocksInstructions base env.schedule 0 c.cpu (blocksPath (remaining c.cpu)) events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution blocksInstructions base env.schedule 0 c.cpu (blocksPath (remaining c.cpu)) events out ∧ cost = events.length
  samePublic a b := PublicFlow blockPublic a.cpu b.cpu

namespace poly1305_blocks

def symbolicRequirements : Stateless.Requirements := blocksSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine blocksSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_blocks call env
    refine ⟨out, events, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed e he a member
  · intro base a b envA envB same _
    obtain ⟨outA, obsA, serialA, actualA, _, _, _⟩ := scheduled_blocks a envA
    obtain ⟨outB, obsB, serialB, actualB, _, _, _⟩ := scheduled_blocks b envB
    rw [← blocks_public same serialA serialB] at actualB
    exact ⟨outA, outB, obsA, obsA.length, ⟨actualA, rfl⟩, ⟨actualB, rfl⟩⟩
  · intro base call env profile events out cost h
    exact h.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : BlocksInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement blocksInstructions base call.cpu.mem
  codeExecutable : ∀ tick cpu, cpu.mem.canExec base (Crypto.Keccak256.byteLength blocksInstructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (Crypto.Keccak256.byteLength blocksInstructions + 2) = true
  ram : ∀ p, (blocksScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer blocksSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < blocksInstructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk blocksInstructions m idx := by
      apply poly1305blocksDecodeAtStarts m profile idx
      rw [← Option.some.inj poly1305blocksDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : (blocksInstructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by
      decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduled_blocks call env.legacy
    have observed := ScheduledExecution.events_eq path checked
    have facts := ScheduledExecution.placement path call.code env.placement (by
      intro j hj
      exact .inl (.inr (caller_region_contains_offset _ call.codeExtent j hj))) env.codeExecutable (by
      intro e he a ha kind
      exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      ScheduledExecution.to_sail path facts valid certify env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => timed.1)

#print axioms equal

end poly1305_blocks
end Crypto.Poly1305.RISCV64
