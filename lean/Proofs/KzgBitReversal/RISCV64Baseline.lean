import Proofs.KzgBitReversal.RISCV64ABI
import Proofs.KzgBitReversal.RISCV64Entry
import Proofs.KzgBitReversal.EthLib
import Proofs.BlsFp6Mul.RISCVPolyViewReplay
import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.SailBorrowPlacement
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (Op execute Replay ScheduledExecution CodeGrants loaded PublicFlow decodeChunk observations observations_append)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_scope restricted_read8 restricted_read64
  restricted_read restricted_exec poly_restore_replay)
open Crypto.X25519.Add.RISCV64 (execute_append)

def codeRegion (base : Addr) : Region := ⟨base, 108⟩
def inputRegion (p : Addr) : Region := ⟨p, 8⟩

def scope (base : Addr) (array : Region) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p ∨ (inputRegion (s.reg 11#5)).Contains p ∨
    (inputRegion (s.reg 12#5)).Contains p
  exclusive := array.Contains

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  codeValid : (codeRegion base).Valid
  image : loaded riscvInstructions base cpu
  executable : CodeGrants riscvInstructions base cpu
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  link : (cpu.reg 1#5).toNat % 2 = 0
  bits : Nat
  bitsPositive : 0 < bits
  bitsFit : bits < 64
  stride : Nat
  multiple : stride % 16 = 0
  lengthArg : cpu.mem.read64 (cpu.reg 11#5) = BitVec.ofNat 64 (2 ^ bits)
  sizeArg : cpu.mem.read64 (cpu.reg 12#5) = BitVec.ofNat 64 stride
  arrayAligned : stride ≠ 0 → (cpu.reg 10#5).toNat % 8 = 0
  extent : (arena (cpu.reg 10#5) bits stride).Valid
  readable : ∀ p, (arena (cpu.reg 10#5) bits stride).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (arena (cpu.reg 10#5) bits stride).Contains p → cpu.mem.canWrite p 1 = true
  arrayCode : (arena (cpu.reg 10#5) bits stride).Disjoint (codeRegion base)
  inputValid : ∀ r ∈ [11#5, 12#5], (inputRegion (cpu.reg r)).Valid
  inputAlign : ∀ r ∈ [11#5, 12#5], (cpu.reg r).toNat % 8 = 0
  inputRead : ∀ r ∈ [11#5, 12#5], ∀ p, (inputRegion (cpu.reg r)).Contains p → cpu.mem.canRead p 1 = true
  arrayInput : ∀ r ∈ [11#5, 12#5], (arena (cpu.reg 10#5) bits stride).Disjoint (inputRegion (cpu.reg r))

abbrev Invocation.array {base : Addr} (call : Invocation base) : Region :=
  arena (call.cpu.reg 10#5) call.bits call.stride

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.array call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base call.array call.cpu) (event tick s)

theorem Invocation.extent_fits {base : Addr} (call : Invocation base) :
    2 ^ call.bits * call.stride ≤ 2 ^ 64 := by
  have extent := call.extent
  change (call.cpu.reg 10#5).toNat + 2 ^ call.bits * call.stride ≤ 2 ^ 64 at extent
  omega

theorem Invocation.stride_fits {base : Addr} (call : Invocation base) : call.stride < 2 ^ 64 := by
  have two : 2 ^ 1 ≤ 2 ^ call.bits := Nat.pow_le_pow_right (by decide : 0 < 2) call.bitsPositive
  have enough := (Nat.mul_le_mul_right call.stride two).trans call.extent_fits
  omega

theorem Invocation.grants {base : Addr} (call : Invocation base) :
    ArenaGrants (call.cpu.reg 10#5) call.bits call.stride call.cpu.mem := by
  intro i j inside
  let off := i.val * call.stride + 8 * j
  have fits : off + 8 ≤ call.array.bytes := by
    have next := Nat.mul_le_mul_right call.stride (show i.val + 1 ≤ 2 ^ call.bits from i.isLt)
    rw [Nat.add_mul, Nat.one_mul] at next
    change off + 8 ≤ 2 ^ call.bits * call.stride
    dsimp [off]
    omega
  have strideAligned : call.stride % 8 = 0 := by have := call.multiple; omega
  have offAligned : off % 8 = 0 := by simp [off, Nat.add_mod, Nat.mul_mod i.val call.stride, strideAligned]
  have baseAligned := call.arrayAligned (by omega)
  have aligned : (call.cpu.reg 10#5 + BitVec.ofNat 64 off).toNat % 8 = 0 := by
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  exact ⟨aligned, caller_region_read _ _ call.extent call.readable _ _ fits,
    caller_region_write _ _ call.extent call.writable _ _ fits⟩

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  values : Array.ofFn (entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) out.mem.read8) =
    EthLib.Cryptography.Kzg.BitReversal.bitReversalPermutation
      (Array.ofFn (entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) call.cpu.mem.read8))
  returns : out.pc = call.cpu.reg 1#5
  status : out.reg 10#5 = 0
  saved : ∀ r ∈ savedRegs, out.reg r = call.cpu.reg r
  frame : ∀ p, (scope base call.array call.cpu).protected p → ¬call.array.Contains p →
    out.mem.cells p = call.cpu.mem.cells p

structure TimingProfile where
  cost : Op → CPU → Nat
  observedCost : List Access → Nat
  law : ∀ op s, cost op s = observedCost (op.accesses s)

def units : TimingProfile := ⟨fun _ _ => 1, fun _ => 1, fun _ _ => rfl⟩

def TimingProfile.traceCost (profile : TimingProfile) (events : List (List Access)) : Nat :=
  (events.map profile.observedCost).sum

inductive Costed (base : Addr) (profile : TimingProfile) {P : Addr → Prop} (env : MemorySchedule P) :
    Nat → CPU → List Op → List (List Access) → CPU → Nat → Prop where
  | nil (tick : Nat) (s : CPU) : Costed base profile env tick s [] [] s 0
  | step {tick : Nat} {s out : CPU} {op : Op} {ops : List Op} {events : List (List Access)} {cost : Nat}
      (fetched : Crypto.Poly1305.RISCV64.fetch riscvInstructions base (s.write (env.advance tick s)) = some op)
      (grants : (op.accesses (s.write (env.advance tick s))).all (Access.permitted (env.advance tick s)) = true)
      (tail : Costed base profile env (tick + 1) (op.step (s.write (env.advance tick s))) ops events out cost) :
      Costed base profile env tick s (op :: ops) (op.accesses (s.write (env.advance tick s)) :: events) out
        (profile.cost op (s.write (env.advance tick s)) + cost)

private theorem costed {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution riscvInstructions base env tick s ops events out) (profile : TimingProfile) :
    Costed base profile env tick s ops events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ tail =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law]
    exact .step fetched grants tail

theorem Costed.erase {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)} {profile : TimingProfile} {cost : Nat}
    (run : Costed base profile env tick s ops events out cost) :
    ScheduledExecution riscvInstructions base env tick s ops events out := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants ih

theorem image_bytes : Crypto.Keccak256.byteLength riscvInstructions = 106 := by decide +kernel

theorem code_held {base : Addr} (call : Invocation base) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength riscvInstructions + 2) :
    (scope base call.array call.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (.inl (caller_region_contains_offset _ call.codeValid j (by simpa only [codeRegion, image_bytes] using fits)))

private abbrev Invocation.borrow {base : Addr} (c : Invocation base) := scope base c.array c.cpu

private theorem input_held {base : Addr} (c : Invocation base) (r : Reg) (which : r ∈ [11#5, 12#5])
    (p : Addr) (inside : (inputRegion (c.cpu.reg r)).Contains p) : c.borrow.protected p := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at which
  rcases which with rfl | rfl
  · exact .inl (.inr (.inl inside))
  · exact .inl (.inr (.inr inside))

private theorem input_grant {base : Addr} (c : Invocation base) (r : Reg) (which : r ∈ [11#5, 12#5]) :
    (restrictMem c.borrow c.cpu.mem).canRead (c.cpu.reg r) 8 = true := by
  have valid := c.inputValid r which
  have held (j : Nat) (fits : j < 8) : c.borrow.protected (c.cpu.reg r + BitVec.ofNat 64 j) := input_held c r which _
    (caller_region_contains_offset _ valid j fits)
  rw [restricted_read held]
  simpa [inputRegion] using caller_region_read _ _ valid (c.inputRead r which) 0 8 (by simp [inputRegion])

def callCode (bits stride : Nat) := prepareInputs ++ invocationCode bits stride

set_option maxHeartbeats 10000000 in
theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay riscvInstructions base call.cpu (callCode call.bits call.stride) events serial ∧
      ScheduledExecution riscvInstructions base env.schedule 0 call.cpu (callCode call.bits call.stride) events out ∧
      events.length ≤ 2 + stepBound call.bits call.stride ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess call.borrow (memoryEvent a) := by
  let s := view call.borrow call.cpu
  let start := entered s
  have image : loaded riscvInstructions base s := by
    intro j fits
    change UInt8.ofBitVec ((restrictMem call.borrow call.cpu.mem).read8 _) = _
    rw [restricted_read8]
    exact call.image j fits
  have exec : CodeGrants riscvInstructions base s := by
    refine ⟨call.executable.align, ?_⟩
    exact (restricted_exec (fun j fits => code_held call j (by omega))).trans call.executable.executable
  have nAlign : (s.reg 11#5).toNat % 8 = 0 := call.inputAlign _ (by simp)
  have dAlign : (s.reg 12#5).toNat % 8 = 0 := call.inputAlign _ (by simp)
  obtain ⟨first, enterPath⟩ := enter_replay s call.pc image exec nAlign dAlign
    (input_grant call _ (by simp)) (input_grant call _ (by simp))
  obtain ⟨mem, pc, reg, order, size⟩ := entered_state s
  have data : start.reg 10#5 = call.cpu.reg 10#5 := reg _ (by decide) (by decide)
  have lengthArg : start.reg 11#5 = BitVec.ofNat 64 (2 ^ call.bits) :=
    order.trans ((restricted_read64 _ _ _).trans call.lengthArg)
  have sizeArg : start.reg 12#5 = BitVec.ofNat 64 call.stride :=
    size.trans ((restricted_read64 _ _ _).trans call.sizeArg)
  have ready : start.pc = base + 4#64 := pc.trans (congrArg (· + 4#64) call.pc)
  have readOne (p : Addr) (h : call.array.Contains p) : start.mem.canRead p 1 = true := by
    rw [mem]
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_read (.inr h) (call.readable p h)
  have writeOne (p : Addr) (h : call.array.Contains p) : start.mem.canWrite p 1 = true := by
    rw [mem]
    exact Crypto.BlsFp12Mul.ARM64.restrict_byte_write h (call.writable p h)
  have grants : ArenaGrants (start.reg 10#5) call.bits call.stride start.mem := by
    rw [data]
    intro i j inside
    obtain ⟨align, _, _⟩ := call.grants i j inside
    let off := i.val * call.stride + 8 * j
    have fits : off + 8 ≤ call.array.bytes := by
      have next := Nat.mul_le_mul_right call.stride (show i.val + 1 ≤ 2 ^ call.bits from i.isLt)
      rw [Nat.add_mul, Nat.one_mul] at next
      change off + 8 ≤ 2 ^ call.bits * call.stride
      dsimp [off]
      omega
    exact ⟨align, caller_region_read _ _ call.extent readOne _ _ fits,
      caller_region_write _ _ call.extent writeOne _ _ fits⟩
  obtain ⟨enteredImage, enteredExec⟩ := enterPath.keeps_code image exec
  obtain ⟨body, bodyPath⟩ := invocation_replay call.bits call.stride start ready enteredImage enteredExec
    call.bitsFit call.stride_fits call.multiple call.extent_fits sizeArg lengthArg grants
  let replay := enterPath.append bodyPath
  have owned := replay.borrowed_accesses (restricted_scope call.borrow call.cpu.mem)
  obtain ⟨serial, physical, viewFinal, frame⟩ := poly_restore_replay replay call.cpu rfl
  obtain ⟨out, actual, agree⟩ := physical.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha)) (fun j fit => code_held call j (by omega))
  have register (r : Reg) : out.reg r = (execute (invocationCode call.bits call.stride) start).reg r := by
    have scheduledReg : out.reg r = serial.reg r := by
      unfold CPU.reg
      rw [agree.registers]
    exact scheduledReg.trans (congrArg (fun t : CPU => t.reg r) viewFinal).symm
  have effect := serial_call call.bits call.stride start call.bitsFit call.stride_fits call.multiple
    call.extent_fits sizeArg lengthArg
  refine ⟨serial, out, first ++ body, physical, actual, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, owned⟩
  · rw [physical.event_count]
    simpa only [callCode, List.length_append, show prepareInputs.length = 2 from rfl] using
      Nat.add_le_add_left (invocation_bound call.bits call.stride) 2
  · have value := effect.values
    rw [data] at value
    have eq : entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) out.mem.read8 =
        entries (call.cpu.reg 10#5) (execute (invocationCode call.bits call.stride) start).mem.read8 := by
      funext i j
      let p := address (call.cpu.reg 10#5) i j
      have inside : call.borrow.protected p := .inr (address_in_arena call.extent i j)
      exact (read8_of_cell p (agree.memory p inside).symm).trans
        ((congrArg (fun t : CPU => t.mem.read8 p) viewFinal).trans (restricted_read8 _ _ _)).symm
    rw [eq, value]
    have input : start.mem.read8 = call.cpu.mem.read8 := by
      rw [mem]
      funext p
      exact restricted_read8 _ _ _
    rw [input]
    exact reference_eq_ethlib _
  · have link : start.reg 1#5 = call.cpu.reg 1#5 := reg _ (by decide) (by decide)
    exact agree.pc.symm.trans ((congrArg CPU.pc viewFinal).symm.trans
      (effect.returns.trans (by rw [link]; exact Crypto.Poly1305.RISCV64.align_link _ call.link)))
  · exact (register _).trans effect.status
  · intro r saved
    have first : r ≠ 11#5 := by intro eq; subst r; simp [savedRegs] at saved
    have second : r ≠ 12#5 := by intro eq; subst r; simp [savedRegs] at saved
    exact (register _).trans ((invocation_registers _ _ start r saved).trans (reg _ first second))
  · intro p inside outside
    exact (agree.memory p inside).symm.trans (frame p outside)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.array call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound call := 2 + stepBound call.bits call.stride
  scheduled := fun {base} call env events out =>
    ScheduledExecution riscvInstructions base env.schedule 0 call.cpu (callCode call.bits call.stride) events out
  costed := fun {base} call env profile events out cost =>
    Costed base profile env.schedule 0 call.cpu (callCode call.bits call.stride) events out cost
  samePublic a b := a.cpu.reg 1#5 = b.cpu.reg 1#5 ∧ a.cpu.reg 10#5 = b.cpu.reg 10#5 ∧
    a.bits = b.bits ∧ a.stride = b.stride ∧ a.cpu.reg 11#5 = b.cpu.reg 11#5 ∧ a.cpu.reg 12#5 = b.cpu.reg 12#5

theorem symbolicEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, rights⟩ := run_call call env
    refine ⟨out, events, ran, bound, result, ?_⟩
    intro e seen access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e seen a found
  · intro base a b envA envB same profile
    obtain ⟨_, outA, eventsA, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, eventsB, replayB, runB, _, _, _⟩ := run_call b envB
    have initial : PublicFlow entryPublic (entered a.cpu) (entered b.cpu) := by
      obtain ⟨_, pcA, regA, nA, dA⟩ := entered_state a.cpu
      obtain ⟨_, pcB, regB, nB, dB⟩ := entered_state b.cpu
      refine ⟨?_, ?_⟩
      · rw [pcA, pcB, a.pc, b.pc]
      intro r member
      simp only [entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero (entered a.cpu)).trans (Crypto.RISCV64.reg_zero (entered b.cpu)).symm
      · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
        exact same.1
      · rw [regA _ (by decide) (by decide), regB _ (by decide) (by decide)]
        exact same.2.1
      · rw [nA, nB, a.lengthArg, b.lengthArg, same.2.2.1]
      · rw [dA, dB, a.sizeArg, b.sizeArg, same.2.2.2.1]
    have trace : eventsA = eventsB := by
      rw [replayA.observations_eq, replayB.observations_eq, ← same.2.2.1, ← same.2.2.2.1]
      rw [callCode, observations_append, observations_append, enter_trace, enter_trace,
        a.pc, b.pc, same.2.2.2.2.1, same.2.2.2.2.2]
      exact congrArg (_ ++ ·) (invocation_trace a.bits a.stride initial)
    rw [← trace] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end Crypto.KzgBitReversal.RISCV64
