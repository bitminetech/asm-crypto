import Proofs.Ed25519ScalarReduce.X86AmbientScheduling

namespace Crypto.Ed25519.ScalarReduce.X86_64.Standard
set_option maxRecDepth 12000
set_option maxHeartbeats 6000000
open X86 Crypto.Baseline
open Crypto.Ed25519.ScalarReduce.X86_64
open Crypto.Ed25519.ScalarMul.X86_64 (Readable)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.X86_64 (Event ReportedAccess)
open Crypto.X86_64.Linked (LinkedSchedule LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)

structure Invocation (base : Val) where
  cpu : Cpu
  authority : Authority
  entry : cpu.rip = base
  live : cpu.ms = none
  code : ∀ text : Text, loaded text.bytes (text.address base) cpu
  codeValid : ∀ text : Text, (text.region base).Valid
  codeAccess : ∀ (text : Text) (p : Val), (text.region base).Contains p → canonical p = true ∧ authority.executable p
  pool : Readable (poolRegion base) authority
  poolWords : ∀ i : Fin 17,
    cpu.mem.readSize .q ((poolRegion base).base + BitVec.ofNat 64 (8 * i.val)) =
      BitVec.ofNat 64 modulusWords[i.val]!
  input : Readable (inputRegion cpu) authority
  scratch : Readable (scratchRegion cpu) authority
  link : Readable (linkRegion cpu) authority
  outputValid : (outputRegion cpu).Valid
  inputOutput : (inputRegion cpu).Disjoint (outputRegion cpu)
  scratchWrite : ∀ p, (scratchRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  outputWrite : ∀ p, (outputRegion cpu).Contains p → canonical p = true ∧ authority.writable p
  scratchInput : (scratchRegion cpu).Disjoint (inputRegion cpu)
  scratchOutput : (scratchRegion cpu).Disjoint (outputRegion cpu)
  scratchPool : (scratchRegion cpu).Disjoint (poolRegion base)
  scratchLink : (scratchRegion cpu).Disjoint (linkRegion cpu)
  outputPool : (outputRegion cpu).Disjoint (poolRegion base)
  outputLink : (outputRegion cpu).Disjoint (linkRegion cpu)
  outputCode : ∀ text : Text, (outputRegion cpu).Disjoint (text.region base)
  scratchCode : ∀ text : Text, (scratchRegion cpu).Disjoint (text.region base)
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  inputAligned : (inputRegion cpu).base.toNat % 8 = 0
  outputAligned : (outputRegion cpu).base.toNat % 8 = 0
  poolAligned : (poolRegion base).base.toNat % 8 = 0
  returnCanonical : canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true


def Invocation.Environment {base : Val} (c : Invocation base) := Crypto.X86_64.Environment (scopeAt base c.cpu)

noncomputable def clipped {base : Val} (c : Invocation base) : Crypto.Ed25519.ScalarReduce.X86_64.Invocation base := by
  let sc := scopeAt base c.cpu
  let auth : Authority := ⟨fun p => c.authority.readable p ∧ sc.protected p,
    fun p => c.authority.writable p ∧ sc.exclusive p,
    fun p => c.authority.executable p ∧ ∃ t : Text, (t.region base).Contains p⟩
  refine { cpu := c.cpu, authority := auth, entry := c.entry, live := c.live, code := c.code,
           codeValid := c.codeValid, poolWords := c.poolWords, outputValid := c.outputValid,
           inputOutput := c.inputOutput, scratchInput := c.scratchInput, scratchOutput := c.scratchOutput,
           scratchPool := c.scratchPool, scratchLink := c.scratchLink, outputPool := c.outputPool,
           outputLink := c.outputLink, outputCode := c.outputCode, scratchCode := c.scratchCode,
           alignedStack := c.alignedStack, inputAligned := c.inputAligned, outputAligned := c.outputAligned,
           poolAligned := c.poolAligned, returnCanonical := c.returnCanonical,
           permissions := ⟨fun p h => h.2, fun p h => h.2, fun p h => Or.inl (Or.inl h.2)⟩,
           codeAccess := ?_, codeReadOnly := ?_, pool := ?_, input := ?_, scratch := ?_, link := ?_,
           scratchWrite := ?_, outputWrite := ?_ }
  · intro t p hp
    exact ⟨(c.codeAccess t p hp).1, (c.codeAccess t p hp).2, t, hp⟩
  · intro p exec write
    obtain ⟨t, ht⟩ := exec.2
    rcases write.2 with stack | out
    · exact c.scratchCode t p ⟨stack, ht⟩
    · exact c.outputCode t p ⟨out, ht⟩
  · refine ⟨c.pool.extent, ?_⟩
    intro p hp; exact ⟨(c.pool.read p hp).1, (c.pool.read p hp).2, Or.inl (Or.inr (Or.inl hp))⟩
  · refine ⟨c.input.extent, ?_⟩
    intro p hp
    exact ⟨(c.input.read p hp).1, (c.input.read p hp).2,
      Or.inl (Or.inr (Or.inr (Or.inr ⟨hp, fun ho => c.inputOutput p ⟨hp, ho⟩⟩)))⟩
  · refine ⟨c.scratch.extent, ?_⟩
    intro p hp; exact ⟨(c.scratch.read p hp).1, (c.scratch.read p hp).2, Or.inr (Or.inl hp)⟩
  · refine ⟨c.link.extent, ?_⟩
    intro p hp; exact ⟨(c.link.read p hp).1, (c.link.read p hp).2, Or.inl (Or.inr (Or.inr (Or.inl hp)))⟩
  · intro p hp; exact ⟨(c.scratchWrite p hp).1, (c.scratchWrite p hp).2, Or.inl hp⟩
  · intro p hp; exact ⟨(c.outputWrite p hp).1, (c.outputWrite p hp).2, Or.inr hp⟩

private theorem weaken {base : Val} {inner outer : Authority} {s t : Cpu} {events}
    (subset : Crypto.BlsFp6Mul.X86_64.Subset inner outer)
    (path : LinkedReplay (family base) inner s events t) : LinkedReplay (family base) outer s events t := by
  induction path with
  | nil s => exact .nil s
  | step live fetched form observed grants _ ih =>
    exact .step live fetched form observed (Crypto.BlsFp6Mul.X86_64.permits_weaken subset grants) ih

def Result {base : Val} (c : Invocation base) (out : Cpu) : Prop :=
  Crypto.Ed25519.ScalarReduce.X86_64.Result (clipped c) out

private theorem scheduled {base : Val} (c : Invocation base) (env : c.Environment) :
    ∃ out, LinkedSchedule (family base) c.authority env 0 c.cpu (wholeEvents base c.cpu) out ∧
      Result c out ∧ ∀ e ∈ wholeEvents base c.cpu, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  obtain ⟨_, _, numeric⟩ := small.sum_words
  obtain ⟨_, _, body⟩ := small.final_run (small.sum_bounds numeric)
  obtain ⟨_, ret⟩ := body.return_run
  have path := small.whole_observed
  have owned := path.borrowed_accesses small.permissions
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1, fun _ h => h.1, fun _ h => h.1⟩
  have full := weaken subset path
  obtain ⟨m, run, agreement⟩ := full.scheduled_owned env owned small.code_protected 0 c.cpu.mem
    (KeepsBorrowed.refl _ _)
  have ordinary : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule (family base) c.authority env 0 {c.cpu with mem := c.cpu.mem}
    (wholeEvents base c.cpu) {afterReturn base c.cpu with mem := m} at run
  rw [ordinary] at run
  exact ⟨_, run, result_from_schedule small numeric body ret m agreement, owned⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Invocation
  Environment := Invocation.Environment
  Profile := fun _ => Unit
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound _ := code.length + 3 * ScalarMul.X86_64.code.length + Crypto.Ed25519.ScalarAdd.X86_64.code.length
  scheduled := fun {base} c env events out => LinkedSchedule (family base) c.authority env 0 c.cpu events out
  costed := fun {base} c env _ events out cost => LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧ cost = events.length
  samePublic a b := SamePublic a.cpu b.cpu

theorem equal : Stateless.Equal specification.requirements := by
  refine specification.equal ?_ ?_ (fun _ => ()) (fun run => run.1)
  · intro base c env
    obtain ⟨out, run, result, owned⟩ := scheduled c env
    exact ⟨out, wholeEvents base c.cpu, run, (whole_event_length base c.cpu).le, result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ owned e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA, runA, _, _⟩ := scheduled a envA
    obtain ⟨outB, runB, _, _⟩ := scheduled b envB
    have trace : wholeEvents base a.cpu = wholeEvents base b.cpu :=
      whole_events_public (clipped a) (clipped b) same
    rw [← trace] at runB
    exact ⟨outA, outB, wholeEvents base a.cpu, (wholeEvents base a.cpu).length, ⟨runA, rfl⟩, ⟨runB, rfl⟩⟩

end Crypto.Ed25519.ScalarReduce.X86_64.Standard

namespace Crypto.Ed25519.ScalarReduce.X86_64.ed25519_scalar_reduce

def requirements : Crypto.Baseline.Stateless.Requirements := Standard.specification.requirements

theorem equal : Crypto.Baseline.Stateless.Equal requirements := Standard.equal

#print axioms equal
end Crypto.Ed25519.ScalarReduce.X86_64.ed25519_scalar_reduce
