import Proofs.ChaCha20.RISCV64SailLinkedSchedule
import Proofs.RISCV64.Generated.SailChaCha20BlockDecode
import Proofs.RISCV64.Generated.SailChaCha20XorDecode
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.ChaCha20.RISCV64XorTrace
import Proofs.ChaCha20.RISCV64BlockEqual

namespace Crypto.ChaCha20.RISCV64

open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule memoryEvent)
open Crypto.Baseline
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256.RISCV64 (SailTransfer)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions frameSlot)

def xorKeyRegion (s : CPU) : Region := ⟨s.reg 10#5, 32⟩
def xorNonceRegion (s : CPU) : Region := ⟨s.reg 11#5, 12⟩
def xorInputRegion (s : CPU) : Region := ⟨s.reg 13#5, (s.reg 15#5).toNat⟩
def xorOutputRegion (s : CPU) : Region := ⟨s.reg 14#5, (s.reg 15#5).toNat⟩
def xorFrameRegion (s : CPU) : Region := ⟨s.reg 2#5 - 272#64, 272⟩
def xorImageRegion (base : Addr) : Region := ⟨atByte base xorOffset, xorSize⟩

def xorScope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (xorKeyRegion s).Contains p ∨ (xorNonceRegion s).Contains p ∨
    (xorInputRegion s).Contains p ∨ (blockImageRegion base).Contains p ∨ (xorImageRegion base).Contains p
  exclusive p := (xorFrameRegion s).Contains p ∨ (xorOutputRegion s).Contains p

/-- Caller-established borrows, logical permissions, and linked code for the
RV64 wrapper. The stack extent includes the nested block's frame. -/
structure XorInvocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = atByte base xorBodyOffset
  aligned : base.toNat % 2 = 0
  code : loadedLinked base cpu
  blockExec : cpu.mem.canExec base blockSize = true
  xorExec : cpu.mem.canExec (atByte base xorOffset) xorSize = true
  stackAvailable : 272 ≤ (cpu.reg 2#5).toNat
  inputExtent : (xorInputRegion cpu).Valid
  outputExtent : (xorOutputRegion cpu).Valid
  blockExtent : (blockImageRegion base).Valid
  imageExtent : (xorImageRegion base).Valid
  entry : XorEntry cpu
  slots : WrapperStackGrants (wrapperReserve cpu) cpu.mem
  grants : StreamGrants (streamSetup cpu) cpu.mem
  permissions : ScopedPermissions (xorScope base cpu) cpu.mem

structure XorInvocation.Environment {base : Addr} (c : XorInvocation base) where
  schedule : MemorySchedule (xorScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (xorScope base c.cpu) (event tick s)

private theorem copy_bound (w : CopyWidth) (n : Nat) : (copyPath w n).length ≤ 2 + 11 * n := by
  have guard : w.guard.length ≤ 2 := by cases w <;> decide
  have body : w.copy.length ≤ 9 := by cases w <;> decide
  induction n with
  | zero => simpa only [copyPath, Nat.mul_zero, Nat.add_zero] using guard
  | succ n ih => simp only [copyPath, List.length_append, Nat.mul_succ]; omega

private theorem iter_bound (s : CPU) : (iterationPath s).length ≤ 1900 := by
  have args : (blockArguments ++ [localBlockCall]).length = 6 := by decide +kernel
  have choose : (chunkChoice (nestedBlock s)).length ≤ 7 := by
    unfold chunkChoice
    cases decide (remainingBytes (nestedBlock s) < 64) <;> decide +kernel
  have n : chunkLength s ≤ 64 := Nat.min_le_left _ _
  have word := copy_bound .word (chunkLength s / 8)
  have byte := copy_bound .byte (chunkLength s % 8)
  simp only [iterationPath, List.length_append, args, block_path_count]
  omega

private theorem chunks_bound (n : Nat) (s : CPU) : (chunksPath n s).length ≤ 1 + 1900 * n + n := by
  induction n generalizing s with
  | zero => simp [chunksPath]
  | succ n ih =>
    have iter := iter_bound (execute [inputGuard] s)
    have rest := ih (runIteration (execute [inputGuard] s))
    simp only [chunksPath, List.length_append, List.length_singleton, Nat.mul_succ]
    omega

private theorem entry_size (s : CPU) : remainingBytes (streamSetup s) = (s.reg 15#5).toNat := by
  simp (config := { decide := true }) [streamSetup, setup_effect, remainingBytes, Crypto.HMACSHA256.RISCV64.enteredFrame_reg]

theorem xor_path_bound (s : CPU) : (xorPath s).length ≤ 41 + 1901 * (((s.reg 15#5).toNat + 63) / 64) := by
  have pre : xorEnter.length = 20 := by decide +kernel
  have close : xorReturn.length = 16 := by decide +kernel
  have body := chunks_bound ((remainingBytes (streamSetup s) + 63) / 64) (streamSetup s)
  simp only [xorPath, List.length_append, pre, close, entry_size] at body ⊢
  omega

private def platformSafe (i : Op) : Bool := decide (i.destination ≠ some 3#5 ∧ i.destination ≠ some 4#5)

private theorem copy_platform (w : CopyWidth) (n : Nat) : (copyPath w n).all platformSafe = true := by
  have guard : w.guard.all platformSafe = true := by cases w <;> decide +kernel
  have body : w.copy.all platformSafe = true := by cases w <;> decide +kernel
  induction n <;> simp [copyPath, List.all_append, guard, body, *]

set_option maxRecDepth 32768 in
set_option maxHeartbeats 23000000 in
private theorem iter_platform (s : CPU) : (iterationPath s).all platformSafe = true := by
  have native : ((blockArguments ++ [localBlockCall]) ++ blockPath).all platformSafe = true := by decide +kernel
  have choose : (chunkChoice (nestedBlock s)).all platformSafe = true := by
    unfold chunkChoice
    cases decide (remainingBytes (nestedBlock s) < 64) <;> decide +kernel
  simp only [iterationPath, List.all_append, native, choose, copy_platform, Bool.and_true, Bool.true_and]

private theorem chunks_platform (n : Nat) (s : CPU) : (chunksPath n s).all platformSafe = true := by
  have head : [inputGuard].all platformSafe = true := by decide +kernel
  induction n generalizing s with
  | zero => exact head
  | succ n ih =>
    simp only [chunksPath, List.all_append, head, iter_platform, ih, Bool.true_and]

private theorem path_platform (s : CPU) : (xorPath s).all platformSafe = true := by
  have setup : xorEnter.all platformSafe = true := by decide +kernel
  have exit : xorReturn.all platformSafe = true := by decide +kernel
  simp [xorPath, List.all_append, setup, exit, chunks_platform]

private theorem LinkedExecution.keeps {base : Addr} {s t : CPU} {code : List Op} {events : List (List Access)}
    (path : LinkedExecution base s code events t) (r : Reg) (safe : ∀ i ∈ code, i.destination ≠ some r) :
    t.reg r = s.reg r := by
  induction path with
  | nil => rfl
  | @step s t i tail events _ _ _ ih =>
    exact (ih (fun i h => safe i (List.mem_cons_of_mem _ h))).trans (i.keeps_register s r (safe i List.mem_cons_self))

theorem LinkedExecution.keeps_platform {base : Addr} {s out : CPU} {events : List (List Access)}
    (replay : LinkedExecution base s (xorPath s) events out) :
    out.reg 3#5 = s.reg 3#5 ∧ out.reg 4#5 = s.reg 4#5 := by
  have fixed (op : Op) (member : op ∈ xorPath s) :=
    of_decide_eq_true (List.all_eq_true.mp (path_platform s) op member)
  exact ⟨replay.keeps _ (fun op h => (fixed op h).1), replay.keeps _ (fun op h => (fixed op h).2)⟩

private theorem LinkedExecution.keeps_readonly {base : Addr} {s t : CPU} {code : List Op}
    {events : List (List Access)} (path : LinkedExecution base s code events t)
    {scope : BorrowScope} (grant : ScopedPermissions scope s.mem) (p : Addr) (outside : ¬scope.exclusive p) :
    t.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s t op tail events _ permitted _ ih =>
    have readonly : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
      cases writes : ((s.mem.perm p).w && !(s.mem.perm p).x)
      · rfl
      · exact False.elim (outside (grant.write p writes))
    exact (ih (grant.preserved (op.perm s))).trans (op.protected s p permitted readonly)

structure NativeXorResult {base : Addr} (c : XorInvocation base) (out : CPU) : Prop where
  output : Crypto.Reference.chacha20Xor (readBytes c.cpu.mem (c.cpu.reg 10#5) 32)
    (UInt32.ofBitVec ((c.cpu.reg 12#5).setWidth 32)) (readBytes c.cpu.mem (c.cpu.reg 11#5) 12)
    (buffer c.cpu.mem (c.cpu.reg 13#5) (c.cpu.reg 15#5).toNat) =
      .ok (buffer out.mem (c.cpu.reg 14#5) (c.cpu.reg 15#5).toNat)
  returns : out.pc = c.cpu.reg 1#5
  stack : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  globalPointer : out.reg 3#5 = c.cpu.reg 3#5
  threadPointer : out.reg 4#5 = c.cpu.reg 4#5
  outside : ∀ p, (xorScope base c.cpu).protected p → ¬(xorScope base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

attribute [local irreducible] runXor xorPath

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6900000 in
private theorem scheduled_xor {base : Addr} (c : XorInvocation base) (env : c.Environment) :
    ∃ out, ScheduledLinkedExecution base env.schedule 0 c.cpu (xorPath c.cpu)
        (observations (xorPath c.cpu) c.cpu) out ∧ NativeXorResult c out ∧
      ∀ e ∈ observations (xorPath c.cpu) c.cpu, ∀ a ∈ e, CallAccess (xorScope base c.cpu) (memoryEvent a) := by
  have serial := xor_replay c.cpu c.entry c.slots c.grants c.aligned c.pc c.code c.blockExec c.xorExec
  have result := xor_serial c.cpu c.entry
  generalize h : runXor c.cpu = done at serial result
  have block (i : Nat) (fit : i < blockSize) : (xorScope base c.cpu).protected (atByte base i) :=
    .inl (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.blockExtent i (Nat.lt_of_lt_of_le fit (Nat.le_add_right _ _)))))))
  have wrapper (i : Nat) (fit : i < xorSize) :
      (xorScope base c.cpu).protected (atByte (atByte base xorOffset) i) :=
    .inl (.inr (.inr (.inr (.inr (caller_region_contains_offset _ c.imageExtent i fit)))))
  obtain ⟨out, replay, same⟩ := serial.scheduled_borrowed c.permissions block wrapper env.schedule
  have reg (r : Reg) : out.reg r = done.reg r := by simp [CPU.reg, same.registers]
  have keep (op : Op) (h : op ∈ xorPath c.cpu) :=
    of_decide_eq_true (List.all_eq_true.mp (path_platform c.cpu) op h)
  refine ⟨out, replay, ⟨?_, same.pc.symm.trans result.returns, (reg _).trans result.stack,
    fun i => (reg _).trans (result.saved i),
    (reg _).trans (serial.keeps _ fun i h => (keep i h).1),
    (reg _).trans (serial.keeps _ fun i h => (keep i h).2),
    fun p held outside => (same.memory p held).symm.trans (serial.keeps_readonly c.permissions p outside)⟩,
    serial.borrowed_accesses c.permissions⟩
  have value : readBytes out.mem (c.cpu.reg 14#5) (c.cpu.reg 15#5).toNat =
      readBytes done.mem (c.cpu.reg 14#5) (c.cpu.reg 15#5).toNat := by
    apply Vector.ext
    intro i hi
    have held := caller_region_contains_offset _ c.outputExtent i hi
    have cell := same.memory _ (.inr (.inr held))
    change done.mem.cells (c.cpu.reg 14#5 + BitVec.ofNat 64 i) =
      out.mem.cells (c.cpu.reg 14#5 + BitVec.ofNat 64 i) at cell
    simp only [readBytes, Vector.getElem_ofFn, Arm64.Memory.read8, cell]
  simpa only [buffer, value] using result.reference

def xorSpecification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := XorInvocation
  Environment := XorInvocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => xorScope base c.cpu
  accesses := List.map memoryEvent
  environmentAccess := fun env => env.event
  permittedEnvironment := fun env => env.permitted
  result := NativeXorResult
  stepBound := fun c => 41 + 1901 * (((c.cpu.reg 15#5).toNat + 63) / 64)
  scheduled := fun {base} c env events out => ScheduledLinkedExecution base env.schedule 0 c.cpu (xorPath c.cpu) events out
  costed := fun {base} c env _ events out cost =>
    ScheduledLinkedExecution base env.schedule 0 c.cpu (xorPath c.cpu) events out ∧ cost = events.length
  samePublic a b := SameXorInputs a.cpu b.cpu

namespace chacha20_xor_body

def symbolicRequirements : Stateless.Requirements := xorSpecification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine xorSpecification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base c env
    obtain ⟨out, replay, result, allowed⟩ := scheduled_xor c env
    have serial := xor_replay c.cpu c.entry c.slots c.grants c.aligned c.pc c.code c.blockExec c.xorExec
    refine ⟨out, _, replay, ?_, result, ?_⟩
    · exact serial.event_count.le.trans (xor_path_bound c.cpu)
    · intro event visited access appears
      obtain ⟨a, member, rfl⟩ := List.mem_map.mp appears
      exact allowed event visited a member
  · intro base a b envA envB same profile
    obtain ⟨outA, execA, _, _⟩ := scheduled_xor a envA
    obtain ⟨outB, execB, _, _⟩ := scheduled_xor b envB
    have trace := xor_public_trace same a.entry b.entry a.pc a.aligned
    rw [← trace] at execB
    exact ⟨outA, outB, _, _, ⟨execA, rfl⟩, ⟨execB, rfl⟩⟩
  · intro base c env profile events out cost execution
    exact execution.1

/-- Live Sail machine and board constraints for each scheduled memory snapshot. -/
structure SailEnvironment {base : Addr} (call : XorInvocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : SailLinkedPlacement base call.cpu.mem
  codeExecutable : ∀ tick cpu address n, cpu.mem.canExec address n = true →
    (address, n) ∈ [(base, Crypto.Keccak256.byteLength blockInstructions + 2),
      (atByte base xorOffset, Crypto.Keccak256.byteLength xorInstructions + 2)] →
    (legacy.schedule.advance tick cpu).canExec address n = true
  ram : ∀ p, (xorScope base call.cpu).protected p → RAMWindow p 1


def sailTransfer : SailTransfer xorSpecification where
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
    have certifyXor (m : Machine) (idx : Nat) (profile : DecodeProfile m)
        (hi : idx < xorInstructions.length) :
        ChunkImageDecodeAt chachaInstruction decodeChunk xorInstructions m idx := by
      apply chacha20xorDecodeAtStarts m profile idx
      rw [← Option.some.inj chacha20xorDecodeStartsComplete]
      exact List.mem_range.mpr hi
    have valid : ((blockInstructions ++ xorInstructions).all fun bytes => (decodeChunk bytes).any validChaCha) = true := by
      decide +kernel
    obtain ⟨_, checked, _, allowed⟩ := scheduled_xor call env.legacy
    have observed := ScheduledLinkedExecution.events_eq path checked
    have blockLength : Crypto.Keccak256.byteLength blockInstructions = blockSize := by decide +kernel
    have xorLength : Crypto.Keccak256.byteLength xorInstructions = xorSize := by decide +kernel
    have block (i : Nat) (fit : i < Crypto.Keccak256.byteLength blockInstructions) :
        (xorScope base call.cpu).protected (atByte base i) :=
      .inl (.inr (.inr (.inr (.inl (caller_region_contains_offset _ call.blockExtent i (by rw [blockLength] at fit; exact Nat.lt_of_lt_of_le fit (Nat.le_add_right _ _)))))))
    have wrapper (i : Nat) (fit : i < Crypto.Keccak256.byteLength xorInstructions) :
        (xorScope base call.cpu).protected (atByte (atByte base xorOffset) i) :=
      .inl (.inr (.inr (.inr (.inr (caller_region_contains_offset _ call.imageExtent i (by simpa [xorLength] using fit))))))
    have facts := ScheduledLinkedExecution.placement path call.code env.placement block wrapper env.codeExecutable (by
      intro e he a ha kind
      exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, system⟩ :=
      ScheduledLinkedExecution.to_sail path facts valid certify certifyXor env.board env.initial
    exact ⟨actual, run, final, system⟩

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun timed => timed.1)

#print axioms equal

end chacha20_xor_body
end Crypto.ChaCha20.RISCV64
