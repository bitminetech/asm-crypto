import Proofs.BlsG1AddSelect.X86Trace
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsG1Double.X86AmbientReplay

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1AddSelect.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Double (pointRegion pointValue)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Add (x86SelectInstructions)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12Conjugate (slice_inside)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.BlsG1Add.X86_64 (checkedLoop)
open Crypto.BlsG1Add.Standard.X86_64 (CanRead CanWrite point_agrees wrapperEvents loopTrace selectorTrace selectorOut selectorEnter
  selectorRelease Probe materialize probesTrace)

/-- Bytes accessible to the selector, with the exact writable workspace windows. -/
def callerScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (scopeAt base s).protected p
  exclusive p := (pointRegion (layout s).out).Contains p ∨
    (layout s).infinity.Contains p ∨ (stack s).Contains p

/-- The 144-byte workspace gap has no read or write access in the transcript. -/
def accessScope (base : Val) (s : Cpu) : BorrowScope where
  shared p := (scopeAt base s).shared p ∨ (layout s).workHead.Contains p
  exclusive := (callerScope base s).exclusive

private theorem access_protected {base : Val} {s : Cpu} {p : Val}
    (r : Resources (layout s)) (held : (accessScope base s).protected p) :
    (callerScope base s).protected p := by
  rcases held with (shared | head) | exclusive
  · exact .inl (.inl shared)
  · exact .inl (.inr (.inl (slice_inside _ 0 432 r.workspace (by change _ ≤ 720; decide) (by decide) p head)))
  · exact .inr exclusive

private theorem access_owned {base : Val} {s : Cpu} {event : AccessEvent}
    (r : Resources (layout s)) (rights : CallAccess (accessScope base s) event) :
    CallAccess (callerScope base s) event :=
  ⟨fun p hit => access_protected r (rights.1 p hit),rights.2⟩

private theorem protected_iff {base : Val} {s : Cpu} {p : Val} (r : Resources (layout s)) :
    (callerScope base s).protected p ↔ (scopeAt base s).protected p := by
  refine ⟨fun h => h.elim id ?_, Or.inl⟩
  rintro (out | infinity | saved)
  · exact .inr (.inl (r.out_inside p out))
  · exact .inr (.inl (infinity_inside r p infinity))
  · exact .inr (.inr saved)

/-- Native entry with ambient permissions, including the incoming return slot. -/
structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  image : loaded x86SelectInstructions base cpu
  codeExecutable : ∀ j < byteLength x86SelectInstructions,
    canonical (base + BitVec.ofNat 64 j) = true ∧ authority.executable (base + BitVec.ofNat 64 j)
  resources : Resources (layout cpu)
  codeValid : (code base).Valid
  poolValid : (pool base).Valid
  stackValid : (stack cpu).Valid
  linkValid : (link cpu).Valid
  stackInput : ∀ side, (stack cpu).Disjoint (pointRegion ((layout cpu).input side))
  stackOut : (stack cpu).Disjoint (pointRegion (layout cpu).out)
  stackPool : (stack cpu).Disjoint (pool base)
  stackCode : (stack cpu).Disjoint (code base)
  stackWork : (stack cpu).Disjoint (layout cpu).workspace
  stackLink : (stack cpu).Disjoint (link cpu)
  workPool : (layout cpu).workspace.Disjoint (pool base)
  workCode : (layout cpu).workspace.Disjoint (code base)
  workLink : (layout cpu).workspace.Disjoint (link cpu)
  outPool : (pointRegion (layout cpu).out).Disjoint (pool base)
  outCode : (pointRegion (layout cpu).out).Disjoint (code base)
  outLink : (pointRegion (layout cpu).out).Disjoint (link cpu)
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  stackAlignment : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (link cpu).base) = true
  readInput : ∀ side, CanRead (pointRegion ((layout cpu).input side)) authority
  readHead : CanRead (layout cpu).workHead authority
  readEnd : CanRead (layout cpu).workEnd authority
  readPool : CanRead (pool base) authority
  readLink : CanRead (link cpu) authority
  readStack : CanRead (stack cpu) authority
  writeStack : CanWrite (stack cpu) authority
  writeInfinity : CanWrite (layout cpu).infinity authority
  writeOut : CanWrite (pointRegion (layout cpu).out) authority
  one : (readWords (byteView cpu.mem) (pool base).base).value = 2^384 % modulus
  inputLink : ∀ side, (pointRegion ((layout cpu).input side)).Disjoint (link cpu)
  workspace : Workspace (layout cpu) (byteView cpu.mem)

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (callerScope base c.cpu)

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (accessScope base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (accessScope base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ (code base).Contains p⟩

private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu, authority := clippedAuthority c, pc := c.pc, live := c.live, image := c.image,
    codeRights := ?_, resources := c.resources, codeValid := c.codeValid, poolValid := c.poolValid,
    stackValid := c.stackValid, linkValid := c.linkValid, stackInput := c.stackInput, stackOut := c.stackOut,
    stackPool := c.stackPool, stackCode := c.stackCode, stackWork := c.stackWork, stackLink := c.stackLink,
    workPool := c.workPool, workCode := c.workCode, workLink := c.workLink, outPool := c.outPool,
    outCode := c.outCode, outLink := c.outLink, inputAlignment := c.inputAlignment,
    outAlignment := c.outAlignment, workAlignment := c.workAlignment, stackAlignment := c.stackAlignment,
    returnCanonical := c.returnCanonical, readInput := ?_, readHead := ?_, readEnd := ?_,
    readPool := ?_, readLink := ?_, readStack := ?_, writeStack := ?_, writeInfinity := ?_, writeOut := ?_,
    one := c.one, permission := ?_, workspace := c.workspace }
  · refine ⟨?_, ?_⟩
    · intro j hj
      exact ⟨(c.codeExecutable j hj).1, (c.codeExecutable j hj).2,
        caller_region_contains_offset _ c.codeValid j hj⟩
    · rintro p ⟨_, image⟩ ⟨_, out | infinity | saved⟩
      · exact c.outCode p ⟨out,image⟩
      · exact c.workCode p ⟨infinity_inside c.resources p infinity,image⟩
      · exact c.stackCode p ⟨saved,image⟩
  · intro side p hit
    exact ⟨(c.readInput side p hit).1,(c.readInput side p hit).2,.inl (.inl (.inr (.inr (.inr ⟨side,hit⟩))))⟩
  · intro p hit
    exact ⟨(c.readHead p hit).1,(c.readHead p hit).2,
      .inl (.inr hit)⟩
  · intro p hit
    exact ⟨(c.readEnd p hit).1,(c.readEnd p hit).2,
      .inr (.inl hit)⟩
  · intro p hit
    exact ⟨(c.readPool p hit).1,(c.readPool p hit).2,.inl (.inl (.inr (.inl hit)))⟩
  · intro p hit
    exact ⟨(c.readLink p hit).1,(c.readLink p hit).2,.inl (.inl (.inr (.inr (.inl hit))))⟩
  · intro p hit
    exact ⟨(c.readStack p hit).1,(c.readStack p hit).2,.inr (.inr (.inr hit))⟩
  · intro p hit
    exact ⟨(c.writeStack p hit).1,(c.writeStack p hit).2,.inr (.inr hit)⟩
  · intro p hit
    exact ⟨(c.writeInfinity p hit).1,(c.writeInfinity p hit).2,.inr (.inl hit)⟩
  · intro p hit
    exact ⟨(c.writeOut p hit).1,(c.writeOut p hit).2,.inl hit⟩
  · refine ⟨fun _ h => (protected_iff c.resources).mp (access_protected c.resources h.2),?_,fun _ h => .inl (.inl h.2)⟩
    rintro p ⟨_,out | infinity | saved⟩
    · exact .inl (c.resources.out_inside p out)
    · exact .inl (infinity_inside c.resources p infinity)
    · exact .inr saved

private theorem clippedRights {base : Val} (c : Call base) :
    ScopedAuthority (accessScope base c.cpu) (clipped c).authority :=
  ⟨fun _ h => h.2,fun _ h => h.2,fun _ h => .inl (.inl (.inl h.2))⟩

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).out = (reference (firstPoint c.cpu) (secondPoint c.cpu)).1
  infinity : pointValue (byteView out.mem) (layout c.cpu).work = (reference (firstPoint c.cpu) (secondPoint c.cpu)).2
  pc : out.rip = c.cpu.mem.readSize .q (link c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (callerScope base c.cpu).protected p → ¬(callerScope base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

/-- Execution in the full caller state and its exact serial frame. -/
private def Scheduled {base : Val} (c : Call base) (env : c.Environment)
    (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    (∀ e ∈ events, CallAccess (accessScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2)) ∧
    ∃ serialOut, LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(callerScope base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p

private theorem schedule {base : Val} (c : Call base) (env : c.Environment)
    {out : Cpu} {events : List Event} (path : LinkedReplay (family base) (clipped c).authority c.cpu events out)
    (serial : SerialResult c.cpu out) :
    ∃ final, Scheduled c env events final ∧ Result c final ∧
      ∀ e ∈ events, CallAccess (callerScope base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  have held (r : Unit) (i : Nat) (hi : i < byteLength ((family base).bytes r)) :
      (callerScope base c.cpu).protected ((family base).address r+BitVec.ofNat 64 i) :=
    .inl (.inl (.inl (caller_region_contains_offset (code base) c.codeValid i hi)))
  have exactAccess := path.borrowed_accesses (clippedRights c)
  have rights e (he : e ∈ events) := access_owned c.resources (exactAccess e he)
  have subset : Crypto.BlsFp6Mul.X86_64.Subset (clipped c).authority c.authority :=
    ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have ambient := Crypto.BlsG1Double.X86Replay.weaken subset path
  obtain ⟨mem,walk,data⟩ :=
    Crypto.BlsG1Double.X86Replay.schedule_owned ambient env rights held 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  rw [start] at walk
  have words (p : Val) (ok : (pointRegion p).Valid)
      (protect : ∀ x, (pointRegion p).Contains x → (callerScope base c.cpu).protected x) :
      pointValue (byteView mem) p = pointValue (byteView out.mem) p := by
    apply point_agrees _ _ _ ok
    intro addr hit
    have h := data addr (protect addr hit)
    simp only [byteView,Arm64.Memory.ofFn,h]
  have output := words (layout c.cpu).out c.resources.out (fun _ h => .inr (.inl h))
  have scratch := words (layout c.cpu).work (infinity_valid c.resources) (fun _ h => .inr (.inr (.inl h)))
  have frame (p : Val) (outside : ¬(callerScope base c.cpu).exclusive p) : out.mem.read p = c.cpu.mem.read p :=
    serial.frame p (fun h => outside (.inl h)) (fun h => outside (.inr (.inl h))) (fun h => outside (.inr (.inr h)))
  exact ⟨_,⟨walk,exactAccess,out,ambient,frame⟩,⟨output.trans serial.value,scratch.trans serial.infinity,
    serial.ret,serial.stack,serial.saved,serial.live,serial.status,path.keeps_platform,
    fun p held outside => (data p held).trans (frame p outside)⟩,rights⟩

private theorem wrapper_count (code : List Instr) (s : Cpu) : (wrapperEvents code s).length = code.length := by
  induction code generalizing s with
  | nil => rfl
  | cons i rest ih => simp only [wrapperEvents,List.length_cons,ih]

private theorem select_count (s : Cpu) (n : Nat) : (loopTrace s n).length = n * checkedLoop.length := by
  induction n with
  | zero => simp [loopTrace]
  | succ k ih => simp only [loopTrace,List.length_append,wrapper_count,ih,Nat.succ_mul]

def stepsBound := selectorEnter.length+(Probe.body .sameS).length+(Probe.body .sameU).length+
  (Probe.body .secondZero).length+(Probe.body .firstZero).length+materialize.length+
  18 * checkedLoop.length+selectorRelease.length

theorem trace_count (s : Cpu) : (selectorTrace s).length = stepsBound := by
  simp only [selectorTrace,stepsBound,probesTrace,List.length_append,wrapper_count,select_count]
  omega

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun c => callerScope _ c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => stepsBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_select

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨path,_,proof⟩ := serial (clipped c)
    obtain ⟨out,walk,result,rights⟩ := schedule c env path proof
    exact ⟨out,_,walk,(trace_count c.cpu).le,result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same _
    obtain ⟨pa,ra,sa⟩ := serial (clipped a)
    obtain ⟨pb,rb,sb⟩ := serial (clipped b)
    obtain ⟨outA,walkA,_,_⟩ := schedule a envA pa sa
    obtain ⟨outB,walkB,_,_⟩ := schedule b envB pb sb
    rw [← selector_public (clipped a) (clipped b) same ra rb] at walkB
    exact ⟨outA,outB,_,_,⟨walkA,rfl⟩,⟨walkB,rfl⟩⟩

#print axioms equal

end bls_g1_add_select
end Crypto.BlsG1AddSelect.X86_64
