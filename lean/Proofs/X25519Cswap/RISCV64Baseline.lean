import Proofs.BlsFp12Mul.ARMBorrowView
import Proofs.BorrowedState
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.HMACSHA256.RISCV64Frame
import Proofs.X25519Cswap.RISCV64Replay
import Proofs.X25519Cswap.Generated.SailX25519CswapDecode
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.RISCV64.SailBorrowPlacement
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative

namespace Crypto.X25519Cswap.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset canExec_cells_eq)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions within_scope SailTransfer)
open Crypto.Poly1305.RISCV64 (Op Replay ScheduledExecution CodeGrants execute loaded PublicFlow
  decodeChunk)

def codeRegion (base : Addr) : Region := ⟨base, 134⟩

def scope (base : Addr) (s : CPU) : BorrowScope where
  shared p := (codeRegion base).Contains p
  exclusive p := (fieldRegion (s.reg 10)).Contains p ∨ (fieldRegion (s.reg 11)).Contains p

structure Invocation (base : Addr) where
  cpu : CPU
  swap : Bool
  pc : cpu.pc = base
  codeValid : (codeRegion base).Valid
  image : loaded instructions base cpu
  baseAligned : base.toNat % 2 = 0
  executable : cpu.mem.canExec base 134 = true
  stackAligned : (cpu.reg 2).toNat % 16 = 0
  link : (cpu.reg 1).toNat % 2 = 0
  access : FieldAccess cpu
  mask : cpu.reg 12 = maskWord swap
  codeLeft : (fieldRegion (cpu.reg 10)).Disjoint (codeRegion base)
  codeRight : (fieldRegion (cpu.reg 11)).Disjoint (codeRegion base)

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_exec restricted_scope)
open Crypto.BlsFp12Mul.ARM64 (restrict_byte_read restrict_byte_write)
open Crypto.ARM64.Imported (allPerm_true_iff)

private noncomputable def Invocation.clipped {base : Addr} (c : Invocation base) : Invocation base := by
  let sc := scope base c.cpu
  refine {c with cpu := view sc c.cpu, image := ?_, executable := ?_, access := ?_}
  · simpa [loaded, view_mem] using c.image
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact Or.inl (caller_region_contains_offset _ c.codeValid _ hi))]
    exact c.executable
  · refine ⟨c.access.layout, c.access.leftAligned, c.access.rightAligned, ?_, ?_, ?_, ?_⟩
    · intro p h
      exact restrict_byte_read (.inr (.inl h)) (c.access.leftRead p h)
    · intro p h
      exact restrict_byte_read (.inr (.inr h)) (c.access.rightRead p h)
    · intro p h
      exact restrict_byte_write (.inl h) (c.access.leftWrite p h)
    · intro p h
      exact restrict_byte_write (.inr h) (c.access.rightWrite p h)

private theorem Invocation.clippedRights {base : Addr} (c : Invocation base) :
    ScopedPermissions (scope base c.cpu) c.clipped.cpu.mem := restricted_scope _ _

private theorem Invocation.codeGrants {base : Addr} (c : Invocation base) : CodeGrants instructions base c.cpu := by
  refine ⟨c.baseAligned, (allPerm_true_iff _ _ _ _).mpr (fun i hi => ?_)⟩
  apply (allPerm_true_iff _ _ _ _).mp c.executable i
  rw [image_length] at hi
  omega

structure Invocation.Environment {base : Addr} (call : Invocation base) where
  schedule : MemorySchedule (scope base call.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick s, EnvironmentAccess (scope base call.cpu) (event tick s)

structure Result {base : Addr} (call : Invocation base) (out : CPU) : Prop where
  status : out.reg 10 = 0
  returns : out.pc = call.cpu.reg 1
  saved : ∀ r ∈ savedRegs, out.reg r = call.cpu.reg r
  left : ∀ i : Fin 4, memoryWord out.mem (call.cpu.reg 10) i.val = (referenceOutput call.cpu call.swap).1 i
  right : ∀ i : Fin 4, memoryWord out.mem (call.cpu.reg 11) i.val = (referenceOutput call.cpu call.swap).2 i
  permissions : ∀ p, (scope base call.cpu).protected p → out.mem.perm p = call.cpu.mem.perm p
  field : Crypto.Reference.X25519Cswap.ProjectsSwap call.swap
    (fun i => memoryWord call.cpu.mem (call.cpu.reg 10) i.val)
    (fun i => memoryWord call.cpu.mem (call.cpu.reg 11) i.val)
    (fun i => memoryWord out.mem (call.cpu.reg 10) i.val)
    (fun i => memoryWord out.mem (call.cpu.reg 11) i.val)
  frame : ∀ p, (scope base call.cpu).protected p → ¬(fieldRegion (call.cpu.reg 10)).Contains p →
    ¬(fieldRegion (call.cpu.reg 11)).Contains p → out.mem.cells p = call.cpu.mem.cells p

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
      (fetched : Crypto.Poly1305.RISCV64.fetch instructions base (s.write (env.advance tick s)) = some op)
      (grants : (op.accesses (s.write (env.advance tick s))).all (Access.permitted (env.advance tick s)) = true)
      (tail : Costed base profile env (tick + 1) (op.step (s.write (env.advance tick s))) ops events out cost) :
      Costed base profile env tick s (op :: ops) (op.accesses (s.write (env.advance tick s)) :: events) out
        (profile.cost op (s.write (env.advance tick s)) + cost)

private theorem costed {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)}
    (run : ScheduledExecution instructions base env tick s ops events out) (profile : TimingProfile) :
    Costed base profile env tick s ops events out (profile.traceCost events) := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ tail =>
    simp only [TimingProfile.traceCost, List.map_cons, List.sum_cons, ← profile.law]
    exact .step fetched grants tail

private theorem Costed.erase {base : Addr} {P : Addr → Prop} {env : MemorySchedule P}
    {tick : Nat} {s out : CPU} {ops : List Op} {events : List (List Access)} {profile : TimingProfile} {cost : Nat}
    (run : Costed base profile env tick s ops events out cost) :
    ScheduledExecution instructions base env tick s ops events out := by
  induction run with
  | nil => exact .nil _ _
  | step fetched grants _ ih => exact .step fetched grants ih

private theorem code_held {base : Addr} (call : Invocation base) (j : Nat)
    (fits : j < Crypto.Keccak256.byteLength instructions + 2) :
    (scope base call.cpu).protected (base + BitVec.ofNat 64 j) :=
  .inl (caller_region_contains_offset _ call.codeValid j (by simpa only [codeRegion, image_length] using fits))

private theorem native_permissions {bytes : List (Array UInt8)} {base : Addr} {P : Addr → Prop}
    {env : MemorySchedule P} {tick start ops trace out} (run : ScheduledExecution bytes base env tick start ops trace out) :
    ∀ p, P p → out.mem.perm p = start.mem.perm p := by
  induction run with
  | nil => exact fun _ _ => rfl
  | @step tick s out op ops trace fetched granted tail ih =>
    intro p held
    have keeps := env.preserves tick s p held
    exact (ih p held).trans ((op.permissions (s.write (env.advance tick s)) p).trans
      (by
        change (env.advance tick s).perm p = s.mem.perm p
        simp only [Arm64.Memory.perm, keeps]))

private theorem replay_execution {bytes base s out code events}
    (path : Replay bytes base s code events out) : out = Crypto.Poly1305.RISCV64.execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
theorem run_call {base : Addr} (call : Invocation base) (env : call.Environment) :
    ∃ serial out events, Replay instructions base call.cpu code events serial ∧
      ScheduledExecution instructions base env.schedule 0 call.cpu code events out ∧
      events.length ≤ 34 ∧ Result call out ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (scope base call.cpu) (memoryEvent a) := by
  let s := call.cpu
  let small := call.clipped
  obtain ⟨events, narrow⟩ := native small.cpu small.access small.pc small.image small.codeGrants
  obtain ⟨_, restored, _, _⟩ := Crypto.Ed25519.FeMul.RISCV64.restore_replay narrow s rfl
  have replay : Replay instructions base s code events (execute code s) := by
    simpa only [replay_execution restored] using restored
  have owned := narrow.borrowed_accesses call.clippedRights
  have effect := serial_result s call.swap call.access.layout call.link call.mask
  generalize execute code s = serial at replay effect
  obtain ⟨out, ran, agree⟩ := replay.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he a ha => within_scope (owned e he a ha))
    (fun j fit => code_held call j (by omega))
  have register (r : Reg) : out.reg r = serial.reg r := by unfold CPU.reg; rw [agree.registers]
  have compare (ptr : Addr) (i : Fin 4)
      (held : ∀ j : Fin 8, (scope base s).protected (wordOffset ptr i.val + BitVec.ofNat 64 j.val)) :
      memoryWord out.mem ptr i.val = memoryWord serial.mem ptr i.val :=
    read64_eq_of_cells _ (fun j => (agree.memory _ (held j)).symm)
  have inside (ptr : Addr) (valid : (fieldRegion ptr).Valid) (i : Fin 4) (j : Fin 8) :
      (fieldRegion ptr).Contains (wordOffset ptr i.val + BitVec.ofNat 64 j.val) := by
    rw [wordOffset, BitVec.add_assoc, ← BitVec.ofNat_add]
    exact caller_region_contains_offset _ valid _ (by change _ < 32; have := i.isLt; have := j.isLt; omega)
  have left (i : Fin 4) : memoryWord out.mem (call.cpu.reg 10) i.val =
      (referenceOutput call.cpu call.swap).1 i := by
    exact (compare _ i (fun j => .inr (.inl (inside _ call.access.layout.leftValid i j)))).trans (effect.left i)
  have right (i : Fin 4) : memoryWord out.mem (call.cpu.reg 11) i.val =
      (referenceOutput call.cpu call.swap).2 i := by
    exact (compare _ i (fun j => .inr (.inr (inside _ call.access.layout.rightValid i j)))).trans (effect.right i)
  refine ⟨serial, out, events, replay, ran, replay.event_count.le.trans (by decide +kernel),
    ⟨(register _).trans effect.status, agree.pc.symm.trans effect.returns, fun r h => (register r).trans (effect.saved r h), left, right, native_permissions ran, Crypto.Reference.X25519Cswap.projectsSwap_of_words _ _ _ _ _ left right, ?_⟩, owned⟩
  · intro p held offA offB
    exact (agree.memory p held).symm.trans (effect.frame p offA offB)

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => TimingProfile
  scope := fun {base} call => scope base call.cpu
  accesses events := events.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := 34
  scheduled := fun {base} call env events out => ScheduledExecution instructions base env.schedule 0 call.cpu code events out
  costed := fun {base} call env profile events out cost => Costed base profile env.schedule 0 call.cpu code events out cost
  samePublic a b := PublicFlow [1#5, 10#5, 11#5] a.cpu b.cpu

private theorem symbolicEqual : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => units) ?_
  · intro base call env
    obtain ⟨_, out, events, _, ran, bound, result, rights⟩ := run_call call env
    refine ⟨out, events, ran, bound, result, ?_⟩
    intro e present access hit
    obtain ⟨a, found, rfl⟩ := List.mem_map.mp hit
    exact rights e present a found
  · intro base a b envA envB same profile
    obtain ⟨_, outA, events, replayA, runA, _, _, _⟩ := run_call a envA
    obtain ⟨_, outB, _, replayB, runB, _, _, _⟩ := run_call b envB
    rw [← public_trace replayA replayB same] at runB
    exact ⟨outA, outB, events, _, costed runA profile, costed runB profile⟩
  · intro base call env profile events out cost run
    exact run.erase

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 132#64) = returnFetchSuffix
  ram : ∀ p, (scope base call.cpu).protected p → RAMWindow p 1

def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out path
    have checked (m : Machine) (idx : Nat) (profile : DecodeProfile m) (fits : idx < instructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk instructions m idx := by
      apply x25519cswapDecodeAtStarts m profile idx
      rw [← Option.some.inj x25519cswapDecodeStartsComplete]
      exact List.mem_range.mpr fits
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, _, serial, _, _, allowed⟩ := run_call call env.legacy
    have observed := ScheduledExecution.events_eq path serial
    have executable (tick : Nat) (s : CPU)
        (before : s.mem.canExec base (Crypto.Keccak256.byteLength instructions + 2) = true) :
        (env.legacy.schedule.advance tick s).canExec base (Crypto.Keccak256.byteLength instructions + 2) = true := by
      have cells (j : Nat) (fit : j < Crypto.Keccak256.byteLength instructions + 2) :=
        env.legacy.schedule.preserves tick s _ (code_held call j fit)
      exact (canExec_cells_eq _ _ _ _ cells).symm.trans before
    have facts := ScheduledExecution.placement path call.image env.placement (fun j fit => code_held call j (by omega)) executable (by
      intro e he a ha kind
      exact data_window_of_scope (allowed e (observed ▸ he) a ha) env.ram kind)
    obtain ⟨actual, run, final, sys⟩ := ScheduledExecution.to_sail path facts valid checked env.board env.initial
    exact ⟨actual, run, final, sys⟩

namespace x25519_cswap

def requirements : BorrowedState.Requirements :=
  ⟨sailTransfer.specification, fun out => out.1.reg 10, fun _ => 0⟩

theorem equal : BorrowedState.Equal requirements :=
  ⟨sailTransfer.equal symbolicEqual (fun _ => units) (fun timed => timed.erase), fun _ _ r => r.status⟩

end x25519_cswap
end Crypto.X25519Cswap.RISCV64
