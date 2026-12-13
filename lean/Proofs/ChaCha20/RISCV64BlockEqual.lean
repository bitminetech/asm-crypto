import Proofs.ChaCha20.RISCV64SailBlockSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.ChaCha20.RISCV64BlockScheduling
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedCallerEntry
import Proofs.Poly1305.BlocksPermissionView

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr Reg CPU Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_outside_delta caller_region_contains_offset caller_region_read caller_region_write)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (SailTransfer within_scope)
open Crypto.Poly1305 (blocksPermissionView blocksView_read8 blocksView_read blocksView_write blocksView_exec blocksView_rv)

def blockKeyRegion (s : CPU) : Region := ⟨key s, 32⟩
def blockCounterRegion (s : CPU) : Region := ⟨s.reg counterReg, 4⟩
def blockNonceRegion (s : CPU) : Region := ⟨nonce s, 12⟩
def blockOutputRegion (s : CPU) : Region := ⟨destination s, 64⟩
def blockFrameRegion (s : CPU) : Region := ⟨frameBase s, 96⟩
def blockImageRegion (base : Addr) : Region := ⟨base, blockSize + 2⟩

def blockScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (blockKeyRegion s).Contains p ∨ (blockNonceRegion s).Contains p ∨ (blockImageRegion base).Contains p ∨ (blockCounterRegion s).Contains p
  exclusive p := (blockFrameRegion s).Contains p ∨ (blockOutputRegion s).Contains p

structure BlockInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  image : loaded base cpu
  baseAligned : base.toNat % 2 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  stackAvailable : 96 ≤ (cpu.reg 2#5).toNat
  keyAligned : (key cpu).toNat % 8 = 0
  counterAligned : (cpu.reg counterReg).toNat % 8 = 0
  nonceAligned : (nonce cpu).toNat % 8 = 0
  outputAligned : (destination cpu).toNat % 8 = 0
  keyExtent : (blockKeyRegion cpu).Valid
  counterExtent : (blockCounterRegion cpu).Valid
  nonceExtent : (blockNonceRegion cpu).Valid
  outputExtent : (blockOutputRegion cpu).Valid
  imageExtent : (blockImageRegion base).Valid
  keyFrame : (blockKeyRegion cpu).Disjoint (blockFrameRegion cpu)
  counterFrame : (blockCounterRegion cpu).Disjoint (blockFrameRegion cpu)
  nonceFrame : (blockNonceRegion cpu).Disjoint (blockFrameRegion cpu)
  outputKey : (blockOutputRegion cpu).Disjoint (blockKeyRegion cpu)
  outputCounter : (blockOutputRegion cpu).Disjoint (blockCounterRegion cpu)
  outputNonce : (blockOutputRegion cpu).Disjoint (blockNonceRegion cpu)
  outputFrame : (blockOutputRegion cpu).Disjoint (blockFrameRegion cpu)
  imageFrame : (blockImageRegion base).Disjoint (blockFrameRegion cpu)
  imageOutput : (blockImageRegion base).Disjoint (blockOutputRegion cpu)
  keyReadable : ∀ p, (blockKeyRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  counterReadable : ∀ p, (blockCounterRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  nonceReadable : ∀ p, (blockNonceRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  outputWritable : ∀ p, (blockOutputRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  stackReadable : ∀ p, (blockFrameRegion cpu).Contains p → cpu.mem.canRead p 1 = true
  stackWritable : ∀ p, (blockFrameRegion cpu).Contains p → cpu.mem.canWrite p 1 = true
  executable : cpu.mem.canExec base blockSize = true
  fetchExtent : cpu.mem.canExec base (blockSize + 2) = true
  fetchLow : cpu.mem.read8 (atByte base blockSize) = 0x13#8
  fetchHigh : cpu.mem.read8 (atByte base (blockSize + 1)) = 0#8

theorem BlockInvocation.frameExtent {base : Addr} (call : BlockInvocation base) :
    (blockFrameRegion call.cpu).Valid := by
  have available := call.stackAvailable
  have limit := (call.cpu.reg 2#5).isLt
  change (call.cpu.reg 2#5 - 96#64).toNat + 96 ≤ 2 ^ 64
  rw [BitVec.toNat_sub]
  change (2 ^ 64 - 96 + (call.cpu.reg 2#5).toNat) % 2 ^ 64 + 96 ≤ 2 ^ 64
  rw [show 2 ^ 64 - 96 + (call.cpu.reg 2#5).toNat = (call.cpu.reg 2#5).toNat - 96 + 2 ^ 64 by omega,
    Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  omega

private theorem apart (x y : Region) (vx : x.Valid) (vy : y.Valid) (separate : x.Disjoint y) (i : Nat)
    (hi : i < x.bytes) : y.bytes ≤ (atByte x.base i - y.base).toNat :=
  caller_outside_delta y vy _ (fun inside => separate _ ⟨caller_region_contains_offset x vx i hi, inside⟩)

theorem BlockInvocation.entry {base : Addr} (c : BlockInvocation base) : BlockEntry c.cpu :=
  ⟨c.returnAligned,
    ⟨fun i hi => apart _ _ c.keyExtent c.outputExtent (fun a h => c.outputKey a h.symm) i hi,
      fun i hi => apart _ _ c.nonceExtent c.outputExtent (fun a h => c.outputNonce a h.symm) i hi,
      fun i hi => apart _ _ c.counterExtent c.outputExtent (fun a h => c.outputCounter a h.symm) i hi⟩,
    fun i hi => apart _ _ c.keyExtent c.frameExtent c.keyFrame i hi,
    fun i hi => apart _ _ c.counterExtent c.frameExtent c.counterFrame i hi,
    fun i hi => apart _ _ c.nonceExtent c.frameExtent c.nonceFrame i hi,
    fun i hi => apart _ _ c.frameExtent c.outputExtent (fun a h => c.outputFrame a h.symm) i hi⟩

private theorem reserve_effect (s : CPU) : reserveBlock.step s = (s.advance 2).put 2#5 (frameBase s) := by
  simp only [reserveBlock, Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    frameBase, BitVec.sub_eq_add_neg]

private theorem BlockInvocation.grants {base : Addr} (c : BlockInvocation base) :
    BlockGrants base (reserveBlock.step c.cpu) := by
  rw [reserve_effect]
  have frame : ((c.cpu.advance 2).put 2#5 (frameBase c.cpu)).reg 2#5 = frameBase c.cpu := by simp
  have k : key ((c.cpu.advance 2).put 2#5 (frameBase c.cpu)) = key c.cpu := by
    simp [key, keyReg]
  have ctr : ((c.cpu.advance 2).put 2#5 (frameBase c.cpu)).reg counterReg = c.cpu.reg counterReg := by
    simp [counterReg]
  have n : nonce ((c.cpu.advance 2).put 2#5 (frameBase c.cpu)) = nonce c.cpu := by
    simp [nonce, nonceReg]
  have o : destination ((c.cpu.advance 2).put 2#5 (frameBase c.cpu)) = destination c.cpu := by
    simp [destination, outputReg]
  refine ⟨c.baseAligned, c.executable, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [k]; have h := c.keyAligned; omega
  · rw [ctr]; have h := c.counterAligned; omega
  · rw [n]; have h := c.nonceAligned; omega
  · rw [o]; have h := c.outputAligned; omega
  · rw [frame, frameBase, BitVec.toNat_sub]
    have stack := c.stackAligned
    change ((2 ^ 64 - 96 + (c.cpu.reg 2#5).toNat) % 2 ^ 64) % 8 = 0
    omega
  · rw [k]
    simpa only [atByte, BitVec.add_zero] using caller_region_read _ _ c.keyExtent c.keyReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  · rw [ctr]
    simpa only [atByte, BitVec.add_zero] using caller_region_read _ _ c.counterExtent c.counterReadable 0 4 (by change 0 + 4 ≤ 4; decide)
  · rw [n]
    simpa only [atByte, BitVec.add_zero] using caller_region_read _ _ c.nonceExtent c.nonceReadable 0 12 (by change 0 + 12 ≤ 12; decide)
  · rw [o]
    simpa only [atByte, BitVec.add_zero] using caller_region_write _ _ c.outputExtent c.outputWritable 0 64 (by change 0 + 64 ≤ 64; decide)
  · rw [frame]
    simpa only [atByte, BitVec.add_zero] using caller_region_read _ _ c.frameExtent c.stackReadable 0 96 (by change 0 + 96 ≤ 96; decide)
  · rw [frame]
    simpa only [atByte, BitVec.add_zero] using caller_region_write _ _ c.frameExtent c.stackWritable 0 96 (by change 0 + 96 ≤ 96; decide)

private noncomputable def BlockInvocation.proofView {base : Addr} (call : BlockInvocation base) :
    BlockInvocation base where
  cpu := call.cpu.write (blocksPermissionView (blockScope base call.cpu) call.cpu.mem)
  image j hj := (congrArg UInt8.ofBitVec (blocksView_read8 _ _ _)).trans (call.image j hj)
  keyReadable p h := blocksView_read _ _ p (.inl (.inl h)) (call.keyReadable p h)
  counterReadable p h := blocksView_read _ _ p (.inl (.inr (.inr (.inr h)))) (call.counterReadable p h)
  nonceReadable p h := blocksView_read _ _ p (.inl (.inr (.inl h))) (call.nonceReadable p h)
  outputWritable p h := blocksView_write _ _ p (.inr h) (call.outputWritable p h)
  stackReadable p h := blocksView_read _ _ p (.inr (.inl h)) (call.stackReadable p h)
  stackWritable p h := blocksView_write _ _ p (.inl h) (call.stackWritable p h)
  executable := blocksView_exec _ _ _ _ (fun i hi =>
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.imageExtent i (by
      change i < blockSize + 2
      omega)))))) call.executable
  fetchExtent := blocksView_exec _ _ _ _ (fun i hi =>
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.imageExtent i hi))))) call.fetchExtent
  fetchLow := (blocksView_read8 _ _ _).trans call.fetchLow
  fetchHigh := (blocksView_read8 _ _ _).trans call.fetchHigh
  __ := call

private theorem block_owned {base : Addr} (call : BlockInvocation base) {events}
    (actual : BlockReplay base call.cpu blockPath events (runBlock call.cpu)) :
    ∀ e ∈ events, ∀ a ∈ e, CallAccess (blockScope base call.cpu) (memoryEvent a) := by
  obtain ⟨obs, replay⟩ := block_replay call.proofView.cpu call.proofView.pc call.proofView.image call.proofView.grants
  have same : SameBlockAddresses call.cpu call.proofView.cpu := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have trace := actual.observed.symm.trans ((block_public_trace same).trans replay.observed)
  rw [trace]
  exact replay.borrowed_accesses blocksView_rv

structure BlockInvocation.Environment {base : Addr} (c : BlockInvocation base) where
  schedule : MemorySchedule (blockScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (blockScope base c.cpu) (event tick state)

structure NativeBlockResult {base : Addr} (c : BlockInvocation base) (out : CPU) : Prop where
  output : readBytes out.mem (destination c.cpu) 64 =
    Crypto.Reference.chacha20Block (readBytes c.cpu.mem (key c.cpu) 32) (UInt32.ofBitVec (counter c.cpu))
      (readBytes c.cpu.mem (nonce c.cpu) 12)
  status : out.reg keyReg = 0#64
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i < 12, out.reg (stackWord i) = c.cpu.reg (stackWord i)
  globalPointer : out.reg 3#5 = c.cpu.reg 3#5
  threadPointer : out.reg 4#5 = c.cpu.reg 4#5
  outside : ∀ p, (blockScope base c.cpu).protected p →
    ¬(blockFrameRegion c.cpu).Contains p → ¬(blockOutputRegion c.cpu).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

private theorem BlockReplay.keeps {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (replay : BlockReplay base s code events t) (reg : Reg) (safe : ∀ op ∈ code, op.destination ≠ some reg) :
    t.reg reg = s.reg reg := by
  induction replay with
  | nil => rfl
  | @step s t op tail events _ _ replay ih =>
    exact (ih (fun op h => safe op (List.mem_cons_of_mem _ h))).trans
      (op.keeps_register s reg (safe op List.mem_cons_self))

set_option maxRecDepth 32768 in
set_option maxHeartbeats 23000000 in
private theorem preserves_platform :
    blockPath.all (fun i => decide (i.destination ≠ some 3#5 ∧ i.destination ≠ some 4#5)) = true := by
  decide +kernel

theorem BlockReplay.keeps_platform {base : Addr} {s out : CPU} {events : List (List Access)}
    (replay : BlockReplay base s blockPath events out) :
    out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 := by
  have fixed (op : Op) (member : op ∈ blockPath) :=
    of_decide_eq_true (List.all_eq_true.mp preserves_platform op member)
  exact ⟨replay.keeps _ (fun op h => (fixed op h).1), replay.keeps _ (fun op h => (fixed op h).2)⟩

attribute [local irreducible] runBlock

set_option maxRecDepth 8192 in
set_option maxHeartbeats 7000000 in
private theorem scheduled_block {base : Addr} (c : BlockInvocation base) (env : c.Environment) :
    ∃ out events, BlockReplay base c.cpu blockPath events (runBlock c.cpu) ∧
      ScheduledBlockExecution base env.schedule 0 c.cpu blockPath events out ∧ events.length ≤ 1721 ∧
      NativeBlockResult c out ∧ ∀ e ∈ events, ∀ a ∈ e, CallAccess (blockScope base c.cpu) (memoryEvent a) := by
  obtain ⟨events, serial⟩ := block_replay c.cpu c.pc c.image c.grants
  have result := block_serial c.cpu c.entry
  have code (i : Nat) (inside : i < blockSize) : (blockScope base c.cpu).protected (atByte base i) :=
    .inl (.inr (.inr (.inl (caller_region_contains_offset _ c.imageExtent i (by change i < blockSize + 2; omega)))))
  have owned := block_owned c serial
  generalize heq : runBlock c.cpu = final at serial result ⊢
  obtain ⟨out, stepped, same⟩ := serial.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha)) code
  have registers (r : Reg) : out.reg r = final.reg r := by simp [CPU.reg, same.registers]
  have fixed (op : Op) (h : op ∈ blockPath) :=
    of_decide_eq_true (List.all_eq_true.mp preserves_platform op h)
  refine ⟨out, events, serial, stepped, (serial.event_count.trans block_path_count).le,
    ⟨?_, (registers _).trans result.status, same.pc.symm.trans result.returns, (registers _).trans result.stack,
      fun i hi => (registers _).trans (result.saved i hi),
      (registers _).trans (serial.keeps _ (fun i h => (fixed i h).1)),
      (registers _).trans (serial.keeps _ (fun i h => (fixed i h).2)), ?_⟩,
    owned⟩
  · rw [← result.output]
    apply Vector.ext
    intro i hi
    have held := caller_region_contains_offset _ c.outputExtent i hi
    have cell := same.memory _ (.inr (.inr held))
    change final.mem.cells (destination c.cpu + BitVec.ofNat 64 i) =
      out.mem.cells (destination c.cpu + BitVec.ofNat 64 i) at cell
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]
  · intro p held frame output
    exact (same.memory p held).symm.trans (result.exterior p
      (caller_outside_delta _ c.frameExtent p frame) (caller_outside_delta _ c.outputExtent p output))

def blockSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := BlockInvocation
  Environment := BlockInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => blockScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := NativeBlockResult
  stepBound := fun _ => 1721
  scheduled := fun {base} c env events out => ScheduledBlockExecution base env.schedule 0 c.cpu blockPath events out
  costed := fun {base} c env _ events out cost =>
    ScheduledBlockExecution base env.schedule 0 c.cpu blockPath events out ∧ cost = events.length
  samePublic a b := SameBlockAddresses a.cpu b.cpu

namespace chacha20_block

def symbolicRequirements : Stateless.Requirements := blockSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine blockSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduled_block c env
    refine ⟨out, events, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
    exact allowed e he a member
  · intro base c d envC envD same profile
    obtain ⟨outC, eventsC, serialC, actualC, _, _, _⟩ := scheduled_block c envC
    obtain ⟨outD, eventsD, serialD, actualD, _, _, _⟩ := scheduled_block d envD
    have events := serialC.observed.symm.trans ((block_public_trace same).trans serialD.observed)
    rw [← events] at actualD
    exact ⟨outC, outD, eventsC, eventsC.length, ⟨actualC, rfl⟩, ⟨actualD, rfl⟩⟩
  · intro base c env profile events out cost exec
    exact exec.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : BlockInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement blockInstructions base call.cpu.mem
  ram : ∀ p, (blockScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer blockSpecification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule chachaInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have certify (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < blockInstructions.length) :
        ChunkImageDecodeAt chachaInstruction decodeChunk blockInstructions m idx := by
      apply chacha20blockDecodeAtStarts m profile idx
      rw [← Option.some.inj chacha20blockDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : (blockInstructions.all fun bytes => (decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduled_block call env.legacy
    have observed := ScheduledBlockExecution.events_eq path checked
    have length : Crypto.Keccak256.byteLength blockInstructions = blockSize := by decide +kernel
    have facts := ScheduledBlockExecution.placement path call.image env.placement (by
      intro j hj
      exact .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.imageExtent j (by change j < blockSize + 2; omega))))))
      (by
        intro tick cpu executable
        rw [length] at executable ⊢
        apply (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mpr
        intro i hi
        have boxed : (blockScope base call.cpu).protected (atByte base i) :=
          .inl (.inr (.inr (.inl (caller_region_contains_offset _ call.imageExtent i hi))))
        have unchanged := env.legacy.schedule.preserves tick cpu _ boxed
        change ((env.legacy.schedule.advance tick cpu).perm (atByte base i)).x = true
        unfold Arm64.Memory.perm
        rw [← unchanged]
        exact (Crypto.ARM64.Imported.allPerm_true_iff _ _ _ _).mp executable i hi) (by
        intro e he a ha kind
        exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      ScheduledBlockExecution.to_sail path facts valid certify env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => timed.1)

#print axioms equal

end chacha20_block
end Crypto.ChaCha20.RISCV64
