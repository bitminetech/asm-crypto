import Proofs.X25519MulA24.RISCV64Replay
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.RISCV64.Generated.SailX25519MulA24Decode
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.X25519.MulA24.RISCV64

open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read restricted_write restricted_exec restricted_scope)

open Crypto.Baseline
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)
open Crypto.X25519.Add.RISCV64 (memoryWords writeWords)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants LeafImage loaded Replay ScheduledExecution Op decodeChunk SameLeafAddresses)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Addr) : Region := ⟨base, 132⟩
def resultAddr (s : CPU) := s.reg 11#5
def leftAddr (s : CPU) := s.reg 10#5
def callScope (base : Addr) (s : CPU) : BorrowScope :=
  scope (resultAddr s) (leftAddr s) (leftAddr s) (codeRegion base).Contains

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded instructions base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  leftAligned : (leftAddr cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  codeExtent : (codeRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  executable : cpu.mem.canExec base 132 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  leftReadable : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
structure ScopedInvocation (base : Addr) extends Invocation base where
  permissions : ScopedPermissions (callScope base cpu) cpu.mem

noncomputable def clipped {base : Addr} (c : Invocation base) : ScopedInvocation base := by
  let sc := callScope base c.cpu
  have eqScope : callScope base (view sc c.cpu) = sc := by
    simp [sc, callScope, resultAddr, leftAddr]
  refine { cpu := view sc c.cpu
           pc := by simpa [resultAddr, leftAddr] using c.pc
           baseAligned := c.baseAligned
           stackAligned := by simpa [resultAddr, leftAddr] using c.stackAligned
           resultAligned := by simpa [resultAddr, leftAddr] using c.resultAligned
           leftAligned := by simpa [resultAddr, leftAddr] using c.leftAligned
           returnAligned := by simpa [resultAddr, leftAddr] using c.returnAligned
           codeExtent := c.codeExtent
           resultExtent := by simpa [resultAddr, leftAddr] using c.resultExtent
           leftExtent := by simpa [resultAddr, leftAddr] using c.leftExtent
           leftDisjoint := by simpa [resultAddr, leftAddr] using c.leftDisjoint
           separateCode := by simpa [resultAddr, leftAddr] using c.separateCode
           code := by simpa [loaded, view_mem] using c.code
           executable := ?_, writable := ?_, leftReadable := ?_, permissions := ?_ }
  · rw [view_mem, restricted_exec (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      exact fixed_protected (caller_region_contains_offset _ c.codeExtent _ hi))]
    exact c.executable
  · intro p hp
    rw [view_mem, restricted_write (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      simpa using (show sc.exclusive p from hp))]
    exact c.writable p hp
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      have out : ¬(fieldRegion (resultAddr c.cpu)).Contains p := fun h => c.leftDisjoint p ⟨h, hp⟩
      simpa using (show sc.protected p from Or.inl (Or.inr ⟨Or.inl hp, out⟩)))]
    exact c.leftReadable p hp
  · change ScopedPermissions (callScope base (view sc c.cpu)) (view sc c.cpu).mem
    rw [eqScope, view_mem]
    exact restricted_scope sc c.cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

private theorem Invocation.grants {base : Addr} (c : Invocation base) :
    LeafGrants leaf base c.cpu := by
  have left : c.cpu.mem.canRead (leftAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.leftExtent c.leftReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have executable : c.cpu.mem.canExec base 130 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  exact ⟨aligned, executable, left, c.leftAligned, c.resultAligned, result⟩

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 132) :
    (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) :=
  fixed_protected (caller_region_contains_offset _ c.codeExtent _ within)

private theorem resultByteHeld {base : Addr} (c : Invocation base) (i : Fin 4) (j : Fin 8) :
    (callScope base c.cpu).protected
      (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) := by
  apply Or.inr
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.resultExtent _ (by
    change 8 * i.val + j.val < 32
    have := i.isLt
    have := j.isLt
    omega)

def nthWord (w : Words) (i : Nat) : Word :=
  match i with
  | 0 => w.low
  | 1 => w.midLow
  | 2 => w.midHigh
  | _ => w.high

private theorem store_as_words (s : CPU) (p : Addr) (w : Words) :
    writeWords s p w = Crypto.HMACSHA256.ARM64.writeWords s.mem p (nthWord w) 4 := by
  simp [writeWords, Crypto.HMACSHA256.ARM64.writeWords, nthWord]

def inputA (s : CPU) := memoryWords s (leftAddr s)
def answer (s : CPU) := result (inputA s)

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  exactWords : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : FieldResult (inputA c.cpu).bytes (memoryWords out (resultAddr c.cpu)).bytes
  status : out.reg 10#5 = 0
  returnPc : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p
  permissions : ∀ p, (callScope base c.cpu).protected p → out.mem.perm p = c.cpu.mem.perm p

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

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

private theorem replay_execution {bytes base s out code events}
    (path : Replay bytes base s code events out) : out = Crypto.Poly1305.RISCV64.execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
private theorem scheduledMul {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out events, Path (base := base) (clipped c).cpu events ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program (events ++ returnEvents (clipped c).cpu) out ∧
      (events ++ returnEvents (clipped c).cpu).length ≤ 41 ∧ Result c out ∧
      ∀ e ∈ events ++ returnEvents (clipped c).cpu, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  let small := clipped c
  obtain ⟨events, phases⟩ := path small.pc small.code small.toInvocation.grants
  have narrow := phases.full
  obtain ⟨lifted, ambient, _, _⟩ := Crypto.Ed25519.FeMul.RISCV64.restore_replay narrow c.cpu rfl
  have checked : Replay instructions base c.cpu program (events ++ returnEvents small.cpu) (run c.cpu) := by
    simpa only [replay_execution ambient, run] using ambient
  have effect : (run c.cpu).mem = writeWords c.cpu (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).pc = c.cpu.reg 1#5 &&& ~~~(1#64) ∧
      (run c.cpu).reg 10#5 = 0 ∧ RepresentsScale (inputA c.cpu).bytes (answer c.cpu).bytes := by
    simpa only [run, resultAddr, leftAddr, answer, inputA] using serial c.cpu
  have regs : ∀ r ∉ localClobbers, (run c.cpu).reg r = c.cpu.reg r := by
    intro r keep
    simpa only [run] using native_registers c.cpu r keep
  generalize run c.cpu = serialState at checked effect regs ⊢
  have accesses : ∀ e ∈ events ++ returnEvents small.cpu, ∀ access ∈ e,
      CallAccess (callScope base c.cpu) (memoryEvent access) := by
    simpa [small, clipped, callScope, resultAddr, leftAddr] using narrow.borrowed_accesses small.permissions
  have code (i : Nat) (inside : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength instructions = 130 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, agreement⟩ := checked.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) code
  obtain ⟨memory, returns, status, _⟩ := effect
  have reg (r : Reg) : out.reg r = serialState.reg r := by simp [CPU.reg, agreement.registers]
  have word (i : Fin 4) : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
      nthWord (answer c.cpu) i.val := by
    have same : out.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) =
        serialState.mem.read64 (resultAddr c.cpu + BitVec.ofNat 64 (8 * i.val)) :=
      read64_eq_of_cells _ (fun j => (agreement.memory _ (resultByteHeld c i j)).symm)
    rw [same, memory, store_as_words, writeWords_word _ _ _ _ _ i.isLt (by decide)]
  have result : memoryWords out (resultAddr c.cpu) = answer c.cpu := by
    have h0 := word 0
    have h1 := word 1
    have h2 := word 2
    have h3 := word 3
    generalize answer c.cpu = w at h0 h1 h2 h3 ⊢
    cases w
    simp [memoryWords, nthWord] at h0 h1 h2 h3 ⊢
    exact ⟨h0, h1, h2, h3⟩
  refine ⟨out, events, phases, ran, by rw [checked.event_count]; decide +kernel,
    ⟨result, by rw [result]; exact result_exact _, (reg 10#5).trans status, agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
      fun r keep => (reg r).trans (regs r keep), ?_, native_permissions ran⟩, accesses⟩
  intro p held outside
  refine (agreement.memory p held).symm.trans ?_
  rw [memory, store_as_words]
  apply writeWords_outside
  exact caller_outside_delta _ c.resultExtent p outside

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => List Access → Nat
  scope := fun {base} c => callScope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 41
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env weight events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = (events.map weight).sum
  samePublic a b := SameLeafAddresses leaf a.cpu b.cpu



def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) ?_
  · intro base call env
    obtain ⟨out, events, _, native, bound, result, allowed⟩ := scheduledMul call env
    refine ⟨out, _, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same weight
    obtain ⟨outA, eventsA, runA, scheduledA, _, _, _⟩ := scheduledMul a envA
    obtain ⟨outB, eventsB, runB, scheduledB, _, _, _⟩ := scheduledMul b envB
    have known : SameLeafAddresses leaf a.cpu b.cpu := same
    have smallSame : SameLeafAddresses leaf (clipped a).cpu (clipped b).cpu :=
      ⟨known.pc, known.link, known.stack, known.state, known.key⟩
    have trace := path_public runA runB smallSame
    rw [← trace] at scheduledB
    exact ⟨outA, outB, _, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 130#64) = returnFetchSuffix
  executable : ∀ tick cpu, cpu.mem.canExec base (byteLength instructions + 2) = true →
    (legacy.schedule.advance tick cpu).canExec base (byteLength instructions + 2) = true
  ram : ∀ p, (callScope base call.cpu).protected p → RAMWindow p 1

set_option maxRecDepth 8192 in
def sailTransfer : SailTransfer specification where
  Environment := SailEnvironment
  lower env := env.legacy
  execution := fun {_base} {call} env events out actual =>
    OpSchedule polyInstruction Op.width Op.step Op.accesses env.legacy.schedule 0 env.machine
      call.cpu events actual out ∧ StateAgrees actual out ∧ SystemRegistersAgree env.machine actual
  realize := by
    intro base call env events out native
    have certify (m : Machine) (i : Nat) (profile : DecodeProfile m) (inside : i < instructions.length) :
        ChunkImageDecodeAt polyInstruction decodeChunk instructions m i := by
      have all : x25519MulA24Starts0 ++ x25519MulA24Starts1 ++ x25519MulA24Starts2 = List.range instructions.length := by
        decide +kernel
      have selected : i ∈ x25519MulA24Starts0 ++ x25519MulA24Starts1 ++ x25519MulA24Starts2 := by
        rw [all]
        exact List.mem_range.mpr inside
      rcases List.mem_append.mp selected with first | last
      · rcases List.mem_append.mp first with a | b
        · exact x25519MulA24DecodePart0 m profile _ a
        · exact x25519MulA24DecodePart1 m profile _ b
      · exact x25519MulA24DecodePart2 m profile _ last
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, checked, _, _, allowed⟩ := scheduledMul call env.legacy
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength instructions = 130 := by decide +kernel
      exact call.codeHeld i (by omega)) env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

namespace x25519_mul_a24

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ _ => 1) (fun run => run.1)

end x25519_mul_a24
end Crypto.X25519.MulA24.RISCV64
