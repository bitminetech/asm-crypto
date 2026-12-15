import Proofs.BlsFp12Frobenius.X86Equal
set_option maxRecDepth 18000
set_option maxHeartbeats 2000000

namespace Crypto.BlsFp12Frobenius.X86_64.Ambient

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess platformState savedReg)
open Crypto.X86_64.FieldReplay (loaded ScheduledExecution)
open Crypto.X86_64.Linked (Family LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFpMul.X86_64 (readLimbs)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFp6Mul.X86_64 (Subset permits_weaken field_weaken)
open Crypto.Keccak256 (byteLength)

open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.X86_64 (CodeAuthority)

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  placed : ∀ image : Image, loaded image.bytes (image.base base) cpu
  executeImage : ∀ image : Image, CodeAuthority image.bytes (image.base base) authority
  wx : ∀ p, authority.executable p → ¬authority.writable p
  codeValid : ∀ image : Image, (image.region base).Valid
  tableValid : ∀ t : Table, (t.region base).Valid
  outputValid : (whole (output cpu)).Valid
  inputValid : (whole (input cpu)).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  stackCode : ∀ image : Image, (stack cpu).Disjoint (image.region base)
  stackInput : (stack cpu).Disjoint (whole (input cpu))
  stackOutput : (stack cpu).Disjoint (whole (output cpu))
  stackLink : (stack cpu).Disjoint (link cpu)
  stackTable : ∀ t : Table, (stack cpu).Disjoint (t.region base)
  outputCode : ∀ image : Image, (whole (output cpu)).Disjoint (image.region base)
  outputLink : (whole (output cpu)).Disjoint (link cpu)
  outputTable : ∀ t : Table, (whole (output cpu)).Disjoint (t.region base)
  placement : (whole (output cpu)).Disjoint (whole (input cpu))
  inputRead : Read (whole (input cpu)) authority
  stackRead : Read (stack cpu) authority
  stackWrite : Write (stack cpu) authority
  linkRead : Read (link cpu) authority
  tableRead : ∀ t : Table, Read (t.region base) authority
  outputWrite : Write (whole (output cpu)) authority
  reduced : ∀ i : Fin 6, (readFp2 (byteView cpu.mem) (laneAddr (input cpu) i)).canonical
  powersValue : ∀ i : Fin 6, readFp2 (byteView cpu.mem) (laneAddr (powers base) i) = table i
  offsets : ∀ i : Fin 6, IndexContents base cpu i
  negModulus : readWords (byteView cpu.mem) (Table.region base .negPool).base = modulusWords
  modulus : ∀ op, readWords (byteView cpu.mem) (Table.region base (.pool op)).base = modulusWords
  inverse : cpu.mem.readSize .q ((Table.region base (.pool .multiply)).base + 48#64) = BitVec.ofNat 64 BlsFpMul.negInverse
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (input cpu).toNat % 8 = 0
  outputAligned : (output cpu).toNat % 8 = 0
  powersAligned : (powers base).toNat % 8 = 0
  initialReturn : canonical (cpu.mem.readSize .q (link cpu).base) = true
  negReturn : canonical (base + 159#64) = true
  mulReturn : canonical (base + 179#64) = true

def Call.Environment {base : Val} (c : Call base) :=
  Crypto.X86_64.Environment (parameters base c.cpu)

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (parameters base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (parameters base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ i : Image, (i.region base).Contains p⟩

private def clipped {base : Val} (c : Call base) : Invocation base := by
  have disjoint (p : Val) (ex : (clippedAuthority c).executable p) (wr : (clippedAuthority c).writable p) :=
    c.wx p ex.1 wr.1
  refine { c with
    authority := clippedAuthority c, executeImage := ?_, wx := disjoint,
    permissions := ⟨fun _ h => h.2, fun _ h => h.2, fun _ h => .inl (.inl h.2)⟩,
    inputRead := ?_, stackRead := ?_, stackWrite := ?_, linkRead := ?_,
    tableRead := ?_, outputWrite := ?_ }
  · intro i
    refine ⟨?_, disjoint⟩
    intro j fits
    obtain ⟨canonical, grant⟩ := (c.executeImage i).code j fits
    exact ⟨canonical, grant, i, caller_region_contains_offset _ (c.codeValid i) j fits⟩
  · exact fun p h => ⟨(c.inputRead p h).1, (c.inputRead p h).2, .inl (.inr (.inr (.inr ⟨h,fun o => c.placement p ⟨o,h⟩⟩)))⟩
  · exact fun p h => ⟨(c.stackRead p h).1, (c.stackRead p h).2, .inr (.inr h)⟩
  · exact fun p h => ⟨(c.stackWrite p h).1, (c.stackWrite p h).2, .inr h⟩
  · exact fun p h => ⟨(c.linkRead p h).1, (c.linkRead p h).2, .inl (.inr (.inr (.inl h)))⟩
  · exact fun t p h => ⟨(c.tableRead t p h).1, (c.tableRead t p h).2, .inl (.inr (.inl ⟨t,h⟩))⟩
  · exact fun p h => ⟨(c.outputWrite p h).1, (c.outputWrite p h).2, .inl h⟩

private theorem sub {base : Val} (c : Call base) : Subset (clipped c).authority c.authority :=
  ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩

theorem scoped_entry {base : Val} (c : Call base) :
    ∃ d : Invocation base, d.cpu = c.cpu ∧ Subset d.authority c.authority :=
  ⟨clipped c, rfl, sub c⟩

theorem weaken_schedule {Kind : Type} {image : Family Kind} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : LinkedSchedule image a env tick s trace t) :
    LinkedSchedule image b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih


private theorem weaken_local {decoder bytes base} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : Crypto.X86_64.FieldReplay.ScheduledExecution decoder bytes base a env tick s trace t) :
    Crypto.X86_64.FieldReplay.ScheduledExecution decoder bytes base b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

private theorem weaken_wrapper {decoder bytes base} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {s t : Cpu} {trace : List Event}
    (rights : Subset a b) (run : ScheduledExecution decoder bytes base a env tick s trace t) :
    ScheduledExecution decoder bytes base b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (permits_weaken rights grants) ih

private theorem lift_scheduled {start : Val} {s t : Cpu} {a b : Authority} {sc : BorrowScope}
    {env : Environment sc} {tick : Nat} {trace : List Event}
    (rights : Subset a b) (run : ScheduledPath start a env tick s trace t) :
    ScheduledPath start b env tick s trace t := by
  induction run with
  | nil => exact .nil _ _
  | call site live fetch pos target grants _ ih =>
    exact .call site live fetch pos target (permits_weaken rights grants) ih
  | localSegment p _ ih => exact .localSegment (weaken_wrapper rights p) ih
  | multiply pc p _ ih => exact .multiply pc (weaken_schedule rights p) ih
  | negate p _ ih => exact .negate (weaken_local (decoder := Crypto.BlsFpNeg.X86_64.Standard.decodeChunk) rights p) ih

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => parameters base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => ScheduledResult (clipped c)
  stepBound := fun _ => traceCount
  scheduled := fun {base} c env events out => ScheduledPath base c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost =>
    ScheduledPath base c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_fp12_frobenius

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun h => h.1)
  · intro base c env
    obtain ⟨out, events, schedule, result, bound, _, access⟩ := scheduled_equal (clipped c) env
    exact ⟨out, events, lift_scheduled (sub c) schedule, bound.le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ access e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, e, scheduleA, _, _, traceA, _⟩ := scheduled_equal (clipped a) envA
    obtain ⟨outB, f, scheduleB, _, _, traceB, _⟩ := scheduled_equal (clipped b) envB
    rw [← transcript_public (clipped a) (clipped b) same traceA traceB] at scheduleB
    exact ⟨outA, outB, e, e.length, ⟨lift_scheduled (sub a) scheduleA, rfl⟩, ⟨lift_scheduled (sub b) scheduleB, rfl⟩⟩

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_fp12_frobenius
end Crypto.BlsFp12Frobenius.X86_64.Ambient

namespace Crypto.BlsFp12Frobenius.X86_64.ADX.Ambient.bls_fp12_frobenius

open Crypto.Baseline

def requirements : Stateless.Requirements :=
  @Crypto.BlsFp12Frobenius.X86_64.Ambient.bls_fp12_frobenius.profileRequirements ⟨true⟩

theorem equal : Stateless.Equal requirements :=
  @Crypto.BlsFp12Frobenius.X86_64.Ambient.bls_fp12_frobenius.profileEqual ⟨true⟩

#print axioms equal

end Crypto.BlsFp12Frobenius.X86_64.ADX.Ambient.bls_fp12_frobenius
