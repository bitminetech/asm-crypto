import Proofs.Ed25519Add.RISCV64Equal
import Proofs.Ed25519FeMul.RISCV64AmbientReplay
import Proofs.Ed25519Add.RISCV64Result
import Proofs.RISCV64.Generated.SailEd25519AddDecode
import Reference.Ed25519AddRFC
import Proofs.X25519Add.Borrow
import Proofs.Poly1305.RISCV64SailSchedule
import Proofs.HMACSHA256.RISCV64SailCall
import Proofs.HMACSHA256.BorrowedNative
import Proofs.HMACSHA256.RISCV64Frame

namespace Crypto.Ed25519.Add.RISCV64.Standard

open Crypto.Ed25519.Add.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view view_mem view_pc view_register restricted_read8 restricted_read restricted_write restricted_exec restricted_scope)

open Crypto.Baseline
open Crypto.X25519.Add (Word Words Words.bytes fieldRegion scope fixed_protected)

open Crypto.X25519.Add (RepresentsSum)
open Crypto.X25519.Add (addCarry38 addLimbs)
open Crypto.RISCV64 (CPU Addr Reg Access MemorySchedule BorrowAgreement memoryEvent)
open Crypto.RISCV64.SailPort
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta caller_region_read caller_region_write
  allPerm_true_iff)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside read64_eq_of_cells)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions SailTransfer within_scope aligned_link)
open Crypto.Poly1305.RISCV64 (LeafGrants LeafImage loaded Replay ScheduledExecution Op decodeChunk)
open Crypto.Keccak256 (byteLength)

def codeRegion (base : Addr) : Region := ⟨base, 170⟩
def resultAddr (s : CPU) := s.reg 12#5
def leftAddr (s : CPU) := s.reg 10#5
def rightAddr (s : CPU) := s.reg 11#5
def callScope (base : Addr) (s : CPU) : BorrowScope :=
  scope (resultAddr s) (leftAddr s) (rightAddr s) (codeRegion base).Contains

structure Invocation (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  code : loaded instructions base cpu
  baseAligned : base.toNat % 8 = 0
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  resultAligned : (resultAddr cpu).toNat % 8 = 0
  leftAligned : (leftAddr cpu).toNat % 8 = 0
  rightAligned : (rightAddr cpu).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0
  codeExtent : (codeRegion base).Valid
  resultExtent : (fieldRegion (resultAddr cpu)).Valid
  leftExtent : (fieldRegion (leftAddr cpu)).Valid
  rightExtent : (fieldRegion (rightAddr cpu)).Valid
  leftDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (leftAddr cpu))
  rightDisjoint : (fieldRegion (resultAddr cpu)).Disjoint (fieldRegion (rightAddr cpu))
  separateCode : (fieldRegion (resultAddr cpu)).Disjoint (codeRegion base)
  executable : cpu.mem.canExec base 170 = true
  writable : ∀ p, (fieldRegion (resultAddr cpu)).Contains p → cpu.mem.canWrite p 1 = true
  leftReadable : ∀ p, (fieldRegion (leftAddr cpu)).Contains p → cpu.mem.canRead p 1 = true
  rightReadable : ∀ p, (fieldRegion (rightAddr cpu)).Contains p → cpu.mem.canRead p 1 = true

noncomputable def clipped {base : Addr} (c : Invocation base) : Crypto.Ed25519.Add.RISCV64.Invocation base := by
  let sc := callScope base c.cpu
  have eqScope : callScope base (view sc c.cpu) = sc := by
    simp [sc, callScope, resultAddr, leftAddr, rightAddr]
  refine { cpu := view sc c.cpu
           pc := by simpa [resultAddr, leftAddr, rightAddr] using c.pc
           baseAligned := c.baseAligned
           stackAligned := by simpa [resultAddr, leftAddr, rightAddr] using c.stackAligned
           resultAligned := by simpa [resultAddr, leftAddr, rightAddr] using c.resultAligned
           leftAligned := by simpa [resultAddr, leftAddr, rightAddr] using c.leftAligned
           rightAligned := by simpa [resultAddr, leftAddr, rightAddr] using c.rightAligned
           returnAligned := by simpa [resultAddr, leftAddr, rightAddr] using c.returnAligned
           codeExtent := c.codeExtent
           resultExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.resultExtent
           leftExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.leftExtent
           rightExtent := by simpa [resultAddr, leftAddr, rightAddr] using c.rightExtent
           leftDisjoint := by simpa [resultAddr, leftAddr, rightAddr] using c.leftDisjoint
           rightDisjoint := by simpa [resultAddr, leftAddr, rightAddr] using c.rightDisjoint
           separateCode := by simpa [resultAddr, leftAddr, rightAddr] using c.separateCode
           code := by simpa [loaded, view_mem] using c.code
           executable := ?_, writable := ?_, leftReadable := ?_, rightReadable := ?_, permissions := ?_ }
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
  · intro p hp
    rw [view_mem, restricted_read (scope := sc) (m := c.cpu.mem) (by
      intro i hi
      have : i = 0 := by omega
      subst i
      have out : ¬(fieldRegion (resultAddr c.cpu)).Contains p := fun h => c.rightDisjoint p ⟨h, hp⟩
      simpa using (show sc.protected p from Or.inl (Or.inr ⟨Or.inr hp, out⟩)))]
    exact c.rightReadable p hp
  · change ScopedPermissions (callScope base (view sc c.cpu)) (view sc c.cpu).mem
    rw [eqScope, view_mem]
    exact restricted_scope sc c.cpu.mem

structure Invocation.Environment {base : Addr} (c : Invocation base) where
  schedule : MemorySchedule (callScope base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (callScope base c.cpu) (event tick state)

private theorem Invocation.grants {base : Addr} (c : Invocation base) :
    LeafGrants leftLeaf base c.cpu ∧ LeafGrants rightLeaf base c.cpu := by
  have left : c.cpu.mem.canRead (leftAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.leftExtent c.leftReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have right : c.cpu.mem.canRead (rightAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_read _ _ c.rightExtent c.rightReadable 0 32 (by change 0 + 32 ≤ 32; decide)
  have result : c.cpu.mem.canWrite (resultAddr c.cpu) 32 = true := by
    simpa only [BitVec.add_zero] using caller_region_write _ _ c.resultExtent c.writable 0 32 (by change 0 + 32 ≤ 32; decide)
  have executable : c.cpu.mem.canExec base 168 = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp c.executable i (by omega))
  have aligned : base.toNat % 2 = 0 := by have := c.baseAligned; omega
  exact ⟨⟨aligned, executable, left, c.leftAligned, c.resultAligned, result⟩,
    ⟨aligned, executable, right, c.rightAligned, c.resultAligned, result⟩⟩

private theorem Invocation.codeHeld {base : Addr} (c : Invocation base) (i : Nat) (within : i < 170) :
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

private theorem exact_arithmetic (a b : Words) :
    (addCarry38 (addCarry38 (addLimbs a b))).1.value =
      Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry (a.value + b.value)) := by
  let final := addCarry38 (addCarry38 (addLimbs a b))
  have total : Crypto.X25519.Add.packed final = Crypto.X25519.Add.foldCarry
      (Crypto.X25519.Add.foldCarry (a.value + b.value)) := by
    simp only [final, Crypto.X25519.Add.packed_fold, Crypto.X25519.Add.packed_sum]
  have ha : a.value < Crypto.X25519.Add.wordBound := a.value_lt
  have hb : b.value < Crypto.X25519.Add.wordBound := b.value_lt
  have bound : Crypto.X25519.Add.packed final < Crypto.X25519.Add.wordBound := by
    rw [total]
    exact Crypto.X25519.Add.foldCarry_twice_bound _ (by omega)
  change final.1.value = _
  rw [← Crypto.X25519.Add.packed_remainder final, Nat.mod_eq_of_lt bound, total]

def inputA (s : CPU) := memoryWords s (leftAddr s)
def inputB (s : CPU) := memoryWords s (rightAddr s)
def answer (s : CPU) := (addCarry38 (addCarry38 (addLimbs (inputA s) (inputB s)))).1

structure Result {base : Addr} (c : Invocation base) (out : CPU) : Prop where
  exactWords : memoryWords out (resultAddr c.cpu) = answer c.cpu
  fieldValue : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes % Crypto.Ed25519.Add.rfcPrime =
    Crypto.Ed25519.Add.rfcSum (inputA c.cpu).bytes (inputB c.cpu).bytes
  exactRepresentative : EthLib.Base.ByteOrder.ofLE (memoryWords out (resultAddr c.cpu)).bytes =
    Crypto.X25519.Add.foldCarry (Crypto.X25519.Add.foldCarry
      (EthLib.Base.ByteOrder.ofLE (inputA c.cpu).bytes + EthLib.Base.ByteOrder.ofLE (inputB c.cpu).bytes))
  status : out.reg 10#5 = 0
  returnPc : out.pc = c.cpu.reg 1#5
  saved : ∀ r ∉ localClobbers, out.reg r = c.cpu.reg r
  outside : ∀ p, (callScope base c.cpu).protected p → ¬(fieldRegion (resultAddr c.cpu)).Contains p →
    out.mem.cells p = c.cpu.mem.cells p

def run (s : CPU) := Crypto.Poly1305.RISCV64.execute program s

attribute [local irreducible] run

private theorem replay_execution {bytes base s out code events}
    (path : Replay bytes base s code events out) : out = Crypto.Poly1305.RISCV64.execute code s := by
  induction path with
  | nil => rfl
  | step _ _ _ ih => exact ih

set_option maxRecDepth 8192 in
private theorem scheduledAdd {base : Addr} (c : Invocation base) (env : c.Environment) :
    ∃ out a b d, Path (base := base) c.cpu a b d ∧
      ScheduledExecution instructions base env.schedule 0 c.cpu program (a ++ b ++ d) out ∧
      (a ++ b ++ d).length ≤ 54 ∧ Result c out ∧
      ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
  obtain ⟨a, b, d, phases⟩ := path c.cpu c.pc c.code c.grants.1 c.grants.2
  have checked : Replay instructions base c.cpu program (a ++ b ++ d) (run c.cpu) := by
    simpa only [run] using phases.full
  have effect : (run c.cpu).mem = writeWords c.cpu (resultAddr c.cpu) (answer c.cpu) ∧
      (run c.cpu).pc = c.cpu.reg 1#5 &&& ~~~(1#64) ∧
      (run c.cpu).reg 10#5 = 0 ∧ RepresentsSum (inputA c.cpu).bytes (inputB c.cpu).bytes (answer c.cpu).bytes := by
    simpa only [run, resultAddr, leftAddr, rightAddr, answer, inputA, inputB] using serial c.cpu
  have regs : ∀ r ∉ localClobbers, (run c.cpu).reg r = c.cpu.reg r := by
    intro r keep
    simpa only [run] using native_registers c.cpu r keep
  generalize eqRun : run c.cpu = serialState at checked effect regs ⊢
  let small := clipped c
  have smallGrants : LeafGrants leftLeaf base small.cpu ∧ LeafGrants rightLeaf base small.cpu := by
    have left : small.cpu.mem.canRead (leftAddr small.cpu) 32 = true := by
      simpa only [BitVec.add_zero] using caller_region_read _ _ small.leftExtent small.leftReadable 0 32 (by change 0 + 32 ≤ 32; decide)
    have right : small.cpu.mem.canRead (rightAddr small.cpu) 32 = true := by
      simpa only [BitVec.add_zero] using caller_region_read _ _ small.rightExtent small.rightReadable 0 32 (by change 0 + 32 ≤ 32; decide)
    have result : small.cpu.mem.canWrite (resultAddr small.cpu) 32 = true := by
      simpa only [BitVec.add_zero] using caller_region_write _ _ small.resultExtent small.writable 0 32 (by change 0 + 32 ≤ 32; decide)
    have executable : small.cpu.mem.canExec base 168 = true :=
      (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp small.executable i (by omega))
    have aligned : base.toNat % 2 = 0 := by have := small.baseAligned; omega
    exact ⟨⟨aligned, executable, left, small.leftAligned, small.resultAligned, result⟩,
      ⟨aligned, executable, right, small.rightAligned, small.resultAligned, result⟩⟩
  obtain ⟨sa, sb, sd, smallPath⟩ := path small.cpu small.pc small.code smallGrants.1 smallGrants.2
  have same : SameAddress small.cpu c.cpu := by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  have trace := path_public smallPath phases same
  have held := smallPath.full.borrowed_accesses small.permissions
  obtain ⟨lifted, liftedPath, _, _⟩ := Crypto.Ed25519.FeMul.RISCV64.restore_replay smallPath.full c.cpu rfl
  have execution := replay_execution liftedPath
  have checkedLift : Replay instructions base c.cpu program (a ++ b ++ d) serialState := by
    rw [← trace]
    simpa only [execution, ← eqRun, run] using liftedPath
  have accesses : ∀ e ∈ a ++ b ++ d, ∀ access ∈ e, CallAccess (callScope base c.cpu) (memoryEvent access) := by
    rw [← trace]
    simpa [small, clipped, callScope, resultAddr, leftAddr, rightAddr] using held
  have code (i : Nat) (inside : i < byteLength instructions) :
      (callScope base c.cpu).protected (base + BitVec.ofNat 64 i) := by
    have length : byteLength instructions = 168 := by decide +kernel
    exact c.codeHeld i (by omega)
  obtain ⟨out, ran, agreement⟩ := checkedLift.scheduled env.schedule 0 (BorrowAgreement.refl _ _)
    (fun e he access ha => within_scope (accesses e he access ha)) code
  obtain ⟨memory, returns, zero, reference⟩ := effect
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
  refine ⟨out, a, b, d, phases, ran, by rw [checked.event_count]; decide +kernel,
    ⟨result, by rw [result]; exact reference, ?_, (reg 10#5).trans zero, agreement.pc.symm.trans (returns.trans (aligned_link _ c.returnAligned)),
      fun r keep => (reg r).trans (regs r keep), ?_⟩, accesses⟩
  · rw [result, Crypto.X25519.Add.ofLE_words, Crypto.X25519.Add.ofLE_words,
      Crypto.X25519.Add.ofLE_words]
    exact exact_arithmetic _ _
  · intro p held outside
    refine (agreement.memory p held).symm.trans ?_
    rw [memory, store_as_words]
    apply writeWords_outside
    exact caller_outside_delta _ c.resultExtent p outside

def specification : BorrowedNative where
  State := CPU
  Event := List Access
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => callScope base c.cpu
  accesses e := e.map memoryEvent
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => 54
  scheduled := fun {base} c env events out => ScheduledExecution instructions base env.schedule 0 c.cpu program events out
  costed := fun {base} c env _ events out cost =>
    ScheduledExecution instructions base env.schedule 0 c.cpu program events out ∧ cost = events.length
  samePublic a b := SameAddress a.cpu b.cpu



def symbolicRequirements : Stateless.Requirements := specification.requirements

theorem symbolicEqual : Stateless.Equal symbolicRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) ?_
  · intro base call env
    obtain ⟨out, a, b, d, _, native, bound, result, allowed⟩ := scheduledAdd call env
    refine ⟨out, _, native, bound, result, ?_⟩
    intro e he access ha
    obtain ⟨access, here, rfl⟩ := List.mem_map.mp ha
    exact allowed e he access here
  · intro base a b envA envB same _
    obtain ⟨outA, la, ra, da, runA, scheduledA, _, _, _⟩ := scheduledAdd a envA
    obtain ⟨outB, lb, rb, db, runB, scheduledB, _, _, _⟩ := scheduledAdd b envB
    have trace := path_public runA runB same
    rw [← trace] at scheduledB
    exact ⟨outA, outB, la ++ ra ++ da, _, ⟨scheduledA, rfl⟩, ⟨scheduledB, rfl⟩⟩
  · intro base c env profile events out cost h
    exact h.1

-- The compressed RET may fetch the following two bytes, so bind each
-- linked symbol to its own independently checked continuation.
structure SailEnvironment {base : Addr} (call : Invocation base) where
  legacy : call.Environment
  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine call.cpu
  placement : ChunkCodePlacement instructions base call.cpu.mem
  suffix : call.cpu.mem.read16 (base + 168#64) = 0x0013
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
      apply ed25519addDecodeAtStarts m profile i
      rw [← Option.some.inj ed25519addDecodeStartsComplete]
      exact List.mem_range.mpr inside
    have valid : (instructions.all fun bytes => (decodeChunk bytes).any validPoly) = true := by decide +kernel
    obtain ⟨_, _, _, _, _, checked, _, _, allowed⟩ := scheduledAdd call env.legacy
    have trace := ScheduledExecution.events_eq native checked
    have facts := ScheduledExecution.placement native call.code env.placement (by
      intro i hi
      have length : byteLength instructions = 168 := by decide +kernel
      exact call.codeHeld i (by omega)) env.executable (by
      intro e he access ha kind
      exact data_window_of_scope (allowed e (trace ▸ he) access ha) env.ram kind)
    exact ScheduledExecution.to_sail native facts valid certify env.board env.initial

namespace ed25519_fe_add

def requirements : Stateless.Requirements := sailTransfer.specification.requirements

theorem equal : Stateless.Equal requirements :=
  sailTransfer.equal symbolicEqual (fun _ => ()) (fun run => run.1)

end ed25519_fe_add
end Crypto.Ed25519.Add.RISCV64.Standard
