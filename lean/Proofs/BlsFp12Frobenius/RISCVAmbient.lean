import Proofs.BlsFp12Frobenius.RISCVFull
import Proofs.BlsFp12Mul.ARMBorrowView
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

namespace Crypto.BlsFp12Frobenius.RISCV64.Ambient

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr Reg MemorySchedule BorrowAgreement)
open Crypto.RISCV64.SailPort
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.HMACSHA256.RISCV64 (PlacedSailTransfer OwnedTiming frameSlot)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.BlsFp12Mul (values element)

open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restricted_read restricted_write restricted_scope
  view_mem view_pc view_regs view_read_coefficients restricted_exec restricted_read8 restricted_read64)
open Crypto.BlsFp12Mul.ARM64 (readFp6_view)
open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.ARM64.Imported (caller_region_contains_offset)

private theorem clip_read {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.protected p) (allow : m.canRead p 1 = true) :
    (restrictMem borrow m).canRead p 1 = true := by
  refine (restricted_read (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

private theorem clip_write {borrow : BorrowScope} {m : Arm64.Memory} {p : Addr}
    (inside : borrow.exclusive p) (allow : m.canWrite p 1 = true) :
    (restrictMem borrow m).canWrite p 1 = true := by
  refine (restricted_write (n := 1) ?_).trans allow
  intro i hi
  have zero : i = 0 := by omega
  simpa [zero] using inside

structure Call (base : Addr) where
  cpu : CPU
  pc : cpu.pc = base
  images : Images base cpu.mem
  even : ∀ image : Image, (image.base base).toNat % 2 = 0
  negateAligned : (negateSite base).toNat % 8 = 0
  codeValid : ∀ image : Image, (image.region base).Valid
  tableValid : ∀ t : Table, (t.region base).Valid
  outputValid : (whole (output cpu)).Valid
  inputValid : (whole (input cpu)).Valid
  stackValid : (stack cpu).Valid
  stackCode : ∀ image : Image, (stack cpu).Disjoint (image.region base)
  stackInput : (stack cpu).Disjoint (whole (input cpu))
  stackOutput : (stack cpu).Disjoint (whole (output cpu))
  stackTable : ∀ t : Table, (stack cpu).Disjoint (t.region base)
  outputCode : ∀ image : Image, (whole (output cpu)).Disjoint (image.region base)
  outputTable : ∀ t : Table, (whole (output cpu)).Disjoint (t.region base)
  placement : (whole (output cpu)).Disjoint (whole (input cpu))
  inputRead : Read (whole (input cpu)) cpu.mem
  stackRead : Read (stack cpu) cpu.mem
  stackWrite : Write (stack cpu) cpu.mem
  tableRead : ∀ t : Table, Read (t.region base) cpu.mem
  outputWrite : Write (whole (output cpu)) cpu.mem
  reduced : ∀ i : Fin 6, (readFp2 cpu.mem (laneAddr (input cpu) i)).canonical
  powersValue : ∀ i : Fin 6, readFp2 cpu.mem (laneAddr (powers base) i) = table i
  offsets : ∀ i : Fin 6, IndexContents base cpu i
  negModulus : readWords cpu.mem (Table.region base .negPool).base = modulusWords
  poolAlign : ∀ op, (Table.region base (.pool op)).base.toNat % 8 = 0
  modulus : ∀ op, readWords cpu.mem (Table.region base (.pool op)).base = modulusWords
  inverse : cpu.mem.read64 ((Table.region base (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  stackAligned : (cpu.reg 2#5).toNat % 16 = 0
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  powersAligned : (powers base).toNat % 8 = 0
  returnAligned : (cpu.reg 1#5).toNat % 2 = 0

private noncomputable def clipped {base : Addr} (c : Call base) : Invocation base := by
  let sc := parameters base c.cpu
  refine { c with
    cpu := view sc c.cpu, images := ?_, permissions := restricted_scope _ _,
    inputRead := ?_, stackRead := ?_, stackWrite := ?_, tableRead := ?_, outputWrite := ?_,
    reduced := ?_, powersValue := ?_, offsets := ?_, negModulus := ?_, modulus := ?_, inverse := ?_ }
  · constructor
    · intro i n fit
      change UInt8.ofBitVec ((view sc c.cpu).mem.read8 _) = _
      rw [view_mem, restricted_read8]
      exact c.images.loaded i n fit
    · intro i
      have held (n : Nat) (h : n < (i.region base).bytes) :
          sc.protected (i.base base + BitVec.ofNat 64 n) :=
        .inl (.inl ⟨i, caller_region_contains_offset _ (c.codeValid i) _ h⟩)
      rw [view_mem, restricted_exec held]
      exact c.images.execute i
  · exact fun p h => clip_read (.inl (.inr (.inr ⟨h, fun o => c.placement p ⟨o,h⟩⟩))) (c.inputRead p h)
  · exact fun p h => clip_read (.inr (.inr h)) (c.stackRead p h)
  · exact fun p h => clip_write (.inr h) (c.stackWrite p h)
  · exact fun i p h => clip_read (.inl (.inr (.inl ⟨i,h⟩))) (c.tableRead i p h)
  · exact fun p h => clip_write (.inl h) (c.outputWrite p h)
  · intro i; rw [view_mem, view_read_coefficients]; exact c.reduced i
  · intro i; rw [view_mem, view_read_coefficients]; exact c.powersValue i
  · intro i
    constructor
    · simpa only [view_mem, Arm64.Memory.read16, restricted_read8] using (c.offsets i).offset
    · simpa only [view_mem, Arm64.Memory.read16, restricted_read8] using (c.offsets i).degree
  · simpa only [view_mem, readWords, restricted_read64] using c.negModulus
  · intro op; simpa only [view_mem, readWords, restricted_read64] using c.modulus op
  · rw [view_mem, restricted_read64]; exact c.inverse

structure Call.Environment {base : Addr} (c : Call base) where
  schedule : MemorySchedule (parameters base c.cpu).protected
  event : Nat → CPU → AccessEvent
  permitted : ∀ tick state, EnvironmentAccess (parameters base c.cpu) (event tick state)

  machine : Machine
  board : ScalarBoard machine
  initial : StateAgrees machine c.cpu
  placement : SailPlacement base (parameters base c.cpu)

structure Result {base : Addr} (c : Call base) (out : CPU) : Prop where
  value : values out.mem (output c.cpu) = reference (element c.cpu.mem (input c.cpu))
  pc : out.pc = c.cpu.reg 1#5
  sp : out.reg 2#5 = c.cpu.reg 2#5
  saved : ∀ i : Fin 13, out.reg (frameSlot i.val).register = c.cpu.reg (frameSlot i.val).register
  platform : ∀ r, r = 3#5 ∨ r = 4#5 → out.reg r = c.cpu.reg r
  status : out.reg 10#5 = 0#64
  frame : ∀ p, (parameters base c.cpu).protected p → ¬ (parameters base c.cpu).exclusive p →
    out.mem.cells p = c.cpu.mem.cells p

def SailExecution {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Observation)) (out : CPU) : Prop :=
  ∃ final, SailPath env.schedule 0 env.machine c.cpu events final out ∧
    StateAgrees final out ∧ SystemRegistersAgree env.machine final

def Executed {base : Addr} (c : Call base) (env : c.Environment)
    (events : List (List Observation)) (out : CPU) : Prop :=
  SailExecution c env events out ∧ ∃ serial, Path base c.cpu events serial ∧
    ∀ p, ¬(parameters base c.cpu).exclusive p → serial.mem.cells p = c.cpu.mem.cells p

private theorem serial_call {base : Addr} (c : Call base) :
    ∃ out events, Path base c.cpu events out ∧ Return c.cpu out ∧ Transcript (clipped c) events := by
  let sc := parameters base c.cpu
  obtain ⟨small, events, walk, result, record⟩ := linked_return (clipped c)
  let idle : MemorySchedule sc.protected := ⟨fun _ s => s.mem,fun _ _ _ _ => rfl⟩
  obtain ⟨serial, _, full, endpoint, unchanged, _, _⟩ :=
    schedule_full (clipped c).codeBorrow walk idle 0 (clipped c).images
      (show (clipped c).cpu = view sc c.cpu from rfl) (BorrowAgreement.refl _ _)
  have value := result.value
  change values small.mem (output c.cpu) = reference (element (view sc c.cpu).mem (input c.cpu)) at value
  rw [endpoint, values, element, view_mem, view_mem, readFp6_view, readFp6_view, readFp6_view, readFp6_view] at value
  have regs (r : Reg) : serial.reg r = small.reg r := by rw [endpoint]; rfl
  have pc : serial.pc = small.pc := by rw [endpoint,view_pc]
  exact ⟨serial,events,full,⟨value,pc.trans result.pc,(regs _).trans result.sp,
    fun i => (regs _).trans (result.saved i),fun r h => (regs _).trans (result.platform r h),
    (regs _).trans result.status,fun p stk dst => unchanged p (fun hit => hit.elim dst stk)⟩,record⟩

theorem serial_pair {base : Addr} (a b : Call base) (same : SamePublic a.cpu b.cpu) :
    ∃ s t events, events.length = traceCount ∧ Path base a.cpu events s ∧ Path base b.cpu events t ∧
      Return a.cpu s ∧ Return b.cpu t := by
  obtain ⟨s,e,p,h,u⟩ := serial_call a
  obtain ⟨t,f,q,k,v⟩ := serial_call b
  have same' : SamePublic (clipped a).cpu (clipped b).cpu := ⟨same.stack,same.input,same.output,same.link⟩
  rw [← transcript_public (clipped a) (clipped b) same' u v] at q
  exact ⟨s,t,e,transcript_count u,p,q,h,k⟩

private theorem realize {base : Addr} (c : Call base) (env : c.Environment) :
    ∃ out events, Executed c env events out ∧ Result c out ∧ Transcript (clipped c) events ∧
      ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters base c.cpu) a.event := by
  let sc := parameters base c.cpu
  obtain ⟨small, events, walk, result, record⟩ := linked_return (clipped c)
  have rights := walk.rights (clipped c).permissions
  obtain ⟨serial, out, full, endpoint, unchanged, path, agree⟩ :=
    schedule_full (clipped c).codeBorrow walk env.schedule 0 (clipped c).images
      (show (clipped c).cpu = view sc c.cpu from rfl) (BorrowAgreement.refl _ _)
  obtain ⟨final, retired, matching, system⟩ :=
    path.to_sail (clipped c).codeBorrow env.placement rights env.board env.initial
  have value := result.value
  change values small.mem (output c.cpu) = reference (element (view sc c.cpu).mem (input c.cpu)) at value
  rw [endpoint, values, element, view_mem, view_mem, readFp6_view, readFp6_view, readFp6_view, readFp6_view] at value
  have valuesEq : values serial.mem (output c.cpu) = values out.mem (output c.cpu) := by
    apply valueLane_injective
    intro i
    rw [lane_value, lane_value]
    apply congrArg BlsFp2Add.Coefficients.values
    apply fp2_bytes_agree _ _ (lane_valid c.outputValid i)
    exact fun p h => agree.memory _ (.inr (.inl (lane_inside c.outputValid i p h)))
  have regs (r : Reg) : out.reg r = small.reg r := by rw [endpoint]; simp only [CPU.reg, agree.registers, view_regs]
  have pc : out.pc = small.pc := by rw [endpoint, view_pc]; exact agree.pc.symm
  exact ⟨out, events, ⟨⟨final, retired, matching, system⟩, serial, full, unchanged⟩,
    ⟨valuesEq.symm.trans value, pc.trans result.pc, (regs _).trans result.sp,
      fun i => (regs _).trans (result.saved i), fun r h => (regs _).trans (result.platform r h),
      (regs _).trans result.status, fun p held away => (agree.memory p held).symm.trans (unchanged p away)⟩, record, rights⟩

def specification : BorrowedNative where
  State := CPU
  Event := List Observation
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := e.map Observation.event
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => traceCount
  scheduled := fun {base} c env events out => Executed c env events out
  costed := fun {base} c env _ events out cost =>
    Executed c env events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

private theorem observed {base : Addr} (c : Call base) {events : List (List Observation)}
    (rights : ∀ e ∈ events, ∀ a ∈ e, CallAccess (parameters base c.cpu) a.event) :
    ∀ e ∈ events, ∀ access ∈ e.map Observation.event, CallAccess (parameters base c.cpu) access := by
  intro e he access ha
  obtain ⟨a, member, rfl⟩ := List.mem_map.mp ha
  exact rights e he a member

namespace bls_fp12_frobenius

def requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, scheduled, result, trace, rights⟩ := realize c env
    exact ⟨out, events, scheduled, (transcript_count trace).le, result, observed c rights⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, pathA, _, traceA, _⟩ := realize a envA
    obtain ⟨outB, f, pathB, _, traceB, _⟩ := realize b envB
    have same' : SamePublic (clipped a).cpu (clipped b).cpu := ⟨same.stack,same.input,same.output,same.link⟩
    rw [← transcript_public (clipped a) (clipped b) same' traceA traceB] at pathB
    exact ⟨outA, outB, e, e.length, ⟨pathA,rfl⟩, ⟨pathB,rfl⟩⟩

#print axioms equal
end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.RISCV64.Ambient
