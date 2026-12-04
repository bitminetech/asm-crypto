import Proofs.KzgBitReversal.RISCV64ABI
import Proofs.KzgBitReversal.RISCV64Trace
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.SailBorrowPlacement
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.ARM64.ImportedCallerEntry

namespace Crypto.KzgBitReversal.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.Poly1305.RISCV64 (Op execute Replay ScheduledExecution CodeGrants loaded PublicFlow decodeChunk)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_region_contains_offset read8_of_cell)

def codeRegion (base : Addr) : Region := ⟨base, 102⟩

def scope (base : Addr) (array : Region) : BorrowScope where
  shared := (codeRegion base).Contains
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
  lengthArg : cpu.reg 11#5 = BitVec.ofNat 64 (2 ^ bits)
  sizeArg : cpu.reg 12#5 = BitVec.ofNat 64 stride
  arrayAligned : stride ≠ 0 → (cpu.reg 10#5).toNat % 8 = 0
  extent : (arena (cpu.reg 10#5) bits stride).Valid
  readable : ∀ p, (arena (cpu.reg 10#5) bits stride).Contains p → cpu.mem.canRead p 1 = true
  writable : ∀ p, (arena (cpu.reg 10#5) bits stride).Contains p → cpu.mem.canWrite p 1 = true
  rights : ScopedPermissions (scope base (arena (cpu.reg 10#5) bits stride)) cpu.mem

abbrev Invocation.array {base : Addr} (call : Invocation base) : Region :=
  arena (call.cpu.reg 10#5) call.bits call.stride

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.array).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base call.array) (event tick s)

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
  values : entries (bits := call.bits) (stride := call.stride) (call.cpu.reg 10#5) out.mem.read8 =
    reference (entries (call.cpu.reg 10#5) call.cpu.mem.read8)
  returns : out.pc = call.cpu.reg 1#5
  saved : ∀ r ∈ savedRegs, out.reg r = call.cpu.reg r
  frame : ∀ p, (scope base call.array).protected p → ¬call.array.Contains p →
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

theorem image_bytes : Crypto.Keccak256.byteLength riscvInstructions = 100 := by decide +kernel

theorem code_held {base : Addr} (call : Invocation base) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength riscvInstructions + 2) :
    (scope base call.array).protected (base + BitVec.ofNat 64 j) :=
  .inl (caller_region_contains_offset _ call.codeValid j (by simpa only [codeRegion, image_bytes] using fits))

theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay riscvInstructions base call.cpu (invocationCode call.bits call.stride) events serial ∧
      ScheduledExecution riscvInstructions base env.schedule 0 call.cpu (invocationCode call.bits call.stride) events out ∧
      events.length ≤ stepBound call.bits call.stride ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base call.array) (memoryEvent a) := by
  let s := call.cpu
  let serial := execute (invocationCode call.bits call.stride) s
  obtain ⟨events, replay⟩ := invocation_replay call.bits call.stride s call.pc call.image call.executable
    call.bitsFit call.stride_fits call.multiple call.extent_fits call.sizeArg call.lengthArg call.grants
  have effect := serial_call call.bits call.stride s call.bitsFit call.stride_fits call.multiple
    call.extent_fits call.sizeArg call.lengthArg
  have owned := replay.borrowed_accesses call.rights
  obtain ⟨out, actual, agree⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha)) (fun j fit => code_held call j (by omega))
  have register (r : Reg) : out.reg r = serial.reg r := by
    unfold CPU.reg
    rw [agree.registers]
  refine ⟨serial, out, events, replay, actual, ?_, ⟨?_, ?_, ?_, ?_⟩, owned⟩
  · rw [replay.event_count]
    exact invocation_bound _ _
  · rw [← effect.values]
    funext i j
    let p := address (s.reg 10#5) i j
    have inside : (scope base call.array).protected p := .inr (address_in_arena call.extent i j)
    exact read8_of_cell p (agree.memory p inside).symm
  · exact agree.pc.symm.trans (effect.returns.trans (Crypto.Poly1305.RISCV64.align_link _ call.link))
  · intro r saved
    exact (register r).trans (invocation_registers _ _ s r saved)
  · intro p inside outside
    exact (agree.memory p inside).symm.trans (replay_outside replay call.rights p outside)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.array
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound call := stepBound call.bits call.stride
  scheduled := fun {base} call env events out =>
    ScheduledExecution riscvInstructions base env.schedule 0 call.cpu (invocationCode call.bits call.stride) events out
  costed := fun {base} call env profile events out cost =>
    Costed base profile env.schedule 0 call.cpu (invocationCode call.bits call.stride) events out cost
  samePublic a b := a.cpu.reg 1#5 = b.cpu.reg 1#5 ∧ a.cpu.reg 10#5 = b.cpu.reg 10#5 ∧
    a.bits = b.bits ∧ a.stride = b.stride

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
    have initial : PublicFlow entryPublic a.cpu b.cpu := by
      refine ⟨a.pc.trans b.pc.symm, ?_⟩
      intro r member
      simp only [entryPublic, List.mem_cons, List.not_mem_nil, or_false] at member
      rcases member with rfl | rfl | rfl | rfl | rfl
      · exact (Crypto.RISCV64.reg_zero a.cpu).trans (Crypto.RISCV64.reg_zero b.cpu).symm
      · exact same.1
      · exact same.2.1
      · rw [a.lengthArg, b.lengthArg, same.2.2.1]
      · rw [a.sizeArg, b.sizeArg, same.2.2.2]
    have trace : eventsA = eventsB := by
      rw [replayA.observations_eq, replayB.observations_eq, ← same.2.2.1, ← same.2.2.2]
      exact invocation_trace a.bits a.stride initial
    rw [← trace] at runB
    exact ⟨outA, outB, eventsA, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

end Crypto.KzgBitReversal.RISCV64
