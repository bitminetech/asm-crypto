import Proofs.BlsFinalExponentiation.X86Schedule
import Proofs.BlsFp12CyclotomicSquareStandard.X86Ambient
set_option maxRecDepth 19000
set_option maxHeartbeats 3500000
set_option autoImplicit false

namespace Crypto.BlsFinalExponentiation.X86_64.Ambient
variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView Environment ReportedAccess)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp6Mul.X86_64 (Subset restrict restricted restriction_subset permits_weaken)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp12Mul (element toFp12 isCanonical)


open Crypto.BlsFp12Mul (whole)
open Crypto.BlsFp6Mul.X86_64 (Read)

structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  size : Nat
  pc : cpu.rip = base
  live : cpu.ms = none
  stackAligned : (cpu.regs.get .rsp).toNat % 16 = 8
  available : 3624 ≤ (cpu.regs.get .rsp).toNat
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  linkValid : (returnSlot cpu).Valid
  valid : (buffers cpu size).Valid
  extent : cpu.mem.readSize .q (cpu.regs.get .rsi) = BitVec.ofNat 64 size
  canonical : isCanonical (byteView cpu.mem) (cpu.regs.get .rdi)
  placed : Placed cpu cpu authority
  code : ∀ i, (text cpu i).Valid
  tables : Tables cpu cpu.mem
  stackInput : (stack cpu).Disjoint (whole (cpu.regs.get .rdi))
  stackOutput : (stack cpu).Disjoint (whole (cpu.regs.get .rdx))
  stackWork : (stack cpu).Disjoint (buffers cpu size).work
  readConstants : ∀ p, Constant cpu p → X86.canonical p = true ∧ authority.readable p
  readInput : Read (whole (cpu.regs.get .rdi)) authority
  readLink : Read (returnSlot cpu) authority
  readExclusive : ∀ p, (parameters cpu size).exclusive p → X86.canonical p = true ∧ authority.readable p
  writeExclusive : ∀ p, (parameters cpu size).exclusive p → X86.canonical p = true ∧ authority.writable p
  separated : ∀ p, (parameters cpu size).exclusive p → ¬(parameters cpu size).shared p
  wx : ∀ p, authority.executable p → ¬authority.writable p


private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    authority := restrict c.authority (parameters c.cpu c.size)
    placed := ⟨c.placed.image,?_⟩
    permissions := restricted _ _
    wx := fun p x w => c.wx p x.1 w.1
    readConstants := fun p h => ⟨(c.readConstants p h).1,(c.readConstants p h).2,.inl (.inr (.inl h))⟩
    readInput := fun p h => ⟨(c.readInput p h).1,(c.readInput p h).2,.inl (.inr (.inr (.inr h)))⟩
    readLink := fun p h => ⟨(c.readLink p h).1,(c.readLink p h).2,.inl (.inr (.inr (.inl h)))⟩
    readExclusive := fun p h => ⟨(c.readExclusive p h).1,(c.readExclusive p h).2,.inr h⟩
    writeExclusive := fun p h => ⟨(c.writeExclusive p h).1,(c.writeExclusive p h).2,h⟩
    cpu := c.cpu
    size := c.size
    pc := c.pc
    live := c.live
    stackAligned := c.stackAligned
    available := c.available
    returnCanonical := c.returnCanonical
    linkValid := c.linkValid
    valid := c.valid
    extent := c.extent
    canonical := c.canonical
    code := c.code
    tables := c.tables
    stackInput := c.stackInput
    stackOutput := c.stackOutput
    stackWork := c.stackWork
    separated := c.separated
  }
  intro i
  refine ⟨?_,fun p x w => c.wx p x.1 w.1⟩
  intro j hj
  have grant := (c.placed.execute i).code j hj
  exact ⟨grant.1,grant.2,.inl (.inl ⟨i,caller_region_contains_offset _ (c.code i) j hj⟩)⟩

private theorem compose {a b c : Authority} (h : Subset a b) (j : Subset b c) : Subset a c :=
  ⟨fun p x => j.read p (h.read p x),fun p x => j.write p (h.write p x),fun p x => j.exec p (h.exec p x)⟩

private theorem lift {a b : Authority} (h : Subset a b) {start s t : Cpu} {events : List Event}
    (run : Path start a s events t) : Path start b s events t := by
  induction run with
  | nil => exact .nil _
  | wrapper front tail ih =>
    refine .wrapper ?_ ih
    clear ih tail
    induction front with
    | nil => exact .nil _
    | @step _ _ r _ _ _ live fetched form seen grants _ rest =>
      exact .step (r := r) live fetched form seen (permits_weaken h grants) rest
  | inverse loc sub path _ ih => exact .inverse loc (compose sub h) path ih
  | conjugate loc sub path _ ih => exact .conjugate loc (compose sub h) path ih
  | frobenius loc sub path _ ih => exact .frobenius loc (compose sub h) path ih
  | power loc sub path _ ih => exact .power loc (compose sub h) path ih
  | multiply loc sub path _ ih => exact .multiply loc (compose sub h) path ih

private theorem lift_schedule {a b : Authority} (h : Subset a b) {start s t : Cpu} {events : List Event}
    {sc : BorrowScope} {env : Environment sc} {tick : Nat}
    (run : ScheduledPath start a env tick s events t) : ScheduledPath start b env tick s events t := by
  induction run with
  | nil => exact .nil _ _
  | wrapper front tail ih =>
    exact .wrapper (BlsFp12CyclotomicSquareStandard.X86_64.Ambient.weaken_schedule h front) ih
  | inverse loc sub path _ ih => exact .inverse loc (compose sub h) path ih
  | conjugate loc sub path _ ih => exact .conjugate loc (compose sub h) path ih
  | frobenius loc sub path _ ih => exact .frobenius loc (compose sub h) path ih
  | power loc sub path _ ih => exact .power loc (compose sub h) path ih
  | multiply loc sub path _ ih => exact .multiply loc (compose sub h) path ih

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (parameters c.cpu c.size)

def Scheduled {base : Val} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  ScheduledPath c.cpu c.authority env 0 c.cpu events out ∧
    ∃ serial, Path c.cpu c.authority c.cpu events serial ∧
      ∀ p, ¬(parameters c.cpu c.size).exclusive p → serial.mem.read p = c.cpu.mem.read p

private theorem establish {base : Val} (c : Call base) (env : Environment (parameters c.cpu c.size))
    {out : Cpu} {events : List Event} (path : Path c.cpu (clipped c).authority c.cpu events out)
    (result : NativeResult (clipped c) out) :
    ∃ final, Scheduled c env events final ∧ Result (clipped c) final ∧
      ∀ e ∈ events, CallAccess (parameters c.cpu c.size) (ReportedAccess e.1 e.2.1 e.2.2) := by
  obtain ⟨_,executed,post,rights⟩ := schedule (clipped c) env path result
  have sub : Subset (clipped c).authority c.authority := restriction_subset _ _
  exact ⟨_, ⟨lift_schedule sub executed, _,lift sub path,result.frame⟩, post, rights⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := fun c => Environment (parameters c.cpu c.size)
  Profile := fun _ => Unit
  scope := fun {_base} c => parameters c.cpu c.size
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := fun c => Result (clipped c)
  stepBound := fun _ => traceBound
  scheduled := fun {_base} c env events out => Scheduled c env events out
  costed := fun {_base} c env _ events out cost =>
    Scheduled c env events out ∧ cost = events.length
  samePublic a b := SamePublic (clipped a) (clipped b)

private theorem complete_execution : specification.Complete := by
  intro base c env
  obtain ⟨_, _, events, path, _, native, _, count⟩ := paired (clipped c) (clipped c) ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨out, executed, result, rights⟩ := establish c env path native
  exact ⟨out, events, executed, count, result, fun e member x atEvent =>
    List.mem_singleton.mp atEvent ▸ rights e member⟩

private theorem timing : specification.Timing := by
  intro base a b envA envB same _
  obtain ⟨_, _, events, pa, pb, ra, rb, _⟩ := paired (clipped a) (clipped b) same
  obtain ⟨outA, sa, _, _⟩ := establish a envA pa ra
  obtain ⟨outB, sb, _, _⟩ := establish b envB pb rb
  exact ⟨outA, outB, events, events.length, ⟨sa, rfl⟩, ⟨sb, rfl⟩⟩

namespace bls_final_exponentiation

def profileRequirements : Stateless.Requirements := specification.requirements

theorem profileEqual : Stateless.Equal profileRequirements :=
  specification.equal complete_execution timing (fun _ => ()) (fun h => h.1)

def requirements : Stateless.Requirements := @profileRequirements ⟨false⟩
omit [FeatureProfile] in
theorem equal : Stateless.Equal requirements := @profileEqual ⟨false⟩

#print axioms equal

end bls_final_exponentiation
end Crypto.BlsFinalExponentiation.X86_64.Ambient

namespace Crypto.BlsFinalExponentiation.X86_64.ADX.Ambient.bls_final_exponentiation

open Crypto.Baseline

def requirements : Stateless.Requirements :=
  @Crypto.BlsFinalExponentiation.X86_64.Ambient.bls_final_exponentiation.profileRequirements ⟨true⟩

theorem equal : Stateless.Equal requirements :=
  @Crypto.BlsFinalExponentiation.X86_64.Ambient.bls_final_exponentiation.profileEqual ⟨true⟩

#print axioms equal

end Crypto.BlsFinalExponentiation.X86_64.ADX.Ambient.bls_final_exponentiation
