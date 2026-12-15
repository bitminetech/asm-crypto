import Proofs.BlsG1AddAffine.X86ADXEqual
import Proofs.HMACSHA256.BorrowedNative
import Proofs.BlsG1Double.X86AmbientReplay

set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1AddAffine.X86_64.ADX.Ambient

open X86 Crypto.Baseline
open Crypto.BlsG1Double (pointRegion pointValue onCurve decode)
open Crypto.X86_64 (Environment Event byteView ReportedAccess platformState savedReg)
open Crypto.X86_64.Linked (LinkedReplay LinkedSchedule CodeAuthority)
open Crypto.HMACSHA256 (BorrowedNative)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.BlsFp2Mul (read_field_agree)

open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def firstPoint (s : Cpu) := BlsG1Double.readPoint (byteView s.mem) (layout s).first
def secondPoint (s : Cpu) := readAffine (byteView s.mem) (layout s).second

/-- Native caller state with the required buffers, linked code and ABI resources. -/
structure Call (base : Val) where
  cpu : Cpu
  authority : Authority
  pc : cpu.rip = base
  live : cpu.ms = none
  code : ∀ r : Image, loaded r.bytes (r.address base) cpu
  codeExtent : ∀ r, (imageRegion base r).Valid
  codeExecutable : ∀ (r : Image) j, j < byteLength r.bytes →
    canonical (r.address base + BitVec.ofNat 64 j) = true ∧ authority.executable (r.address base + BitVec.ofNat 64 j)
  sourceValid : ∀ second, (inputRegion (layout cpu) second).Valid
  outputValid : (pointRegion (layout cpu).destination).Valid
  stackValid : (stackRegion cpu).Valid
  poolValid : ∀ op, (poolRegion base op).Valid
  oneValid : (oneRegion base).Valid
  linkValid : (linkRegion cpu).Valid
  stackSource : ∀ second, (stackRegion cpu).Disjoint (inputRegion (layout cpu) second)
  stackOutput : (stackRegion cpu).Disjoint (pointRegion (layout cpu).destination)
  stackLink : (stackRegion cpu).Disjoint (linkRegion cpu)
  stackPool : ∀ op, (stackRegion cpu).Disjoint (poolRegion base op)
  stackOne : (stackRegion cpu).Disjoint (oneRegion base)
  stackCode : ∀ r, (stackRegion cpu).Disjoint (imageRegion base r)
  outLink : (pointRegion (layout cpu).destination).Disjoint (linkRegion cpu)
  outPool : ∀ op, (pointRegion (layout cpu).destination).Disjoint (poolRegion base op)
  outOne : (pointRegion (layout cpu).destination).Disjoint (oneRegion base)
  outCode : ∀ r, (pointRegion (layout cpu).destination).Disjoint (imageRegion base r)
  disjoint : ∀ second,
    (pointRegion (layout cpu).destination).Disjoint (inputRegion (layout cpu) second)
  readSource : ∀ second, CanRead (inputRegion (layout cpu) second) authority
  readStack : CanRead (stackRegion cpu) authority
  readPool : ∀ op, CanRead (poolRegion base op) authority
  readOne : CanRead (oneRegion base) authority
  readLink : CanRead (linkRegion cpu) authority
  writeStack : CanWrite (stackRegion cpu) authority
  writeOutput : CanWrite (pointRegion (layout cpu).destination) authority
  alignedSource : ∀ second, (source (layout cpu) second).toNat % 8 = 0
  alignedOutput : (layout cpu).destination.toNat % 8 = 0
  alignedStack : (cpu.regs.get .rsp).toNat % 16 = 8
  returnCanonical : canonical (cpu.mem.readSize .q (linkRegion cpu).base) = true
  calleeCanonical : ∀ stage ∈ projectionStages ++ genericStages, canonical (callee base stage) = true
  resumeCanonical : ∀ offset ∈ x86ADXCalls, canonical (resume base offset) = true
  canonicalInput : ∀ second i, inputValue (layout cpu) (byteView cpu.mem) second i < modulus
  oneMatches : (readWords (byteView cpu.mem) (oneRegion base).base).value = 2^384 % modulus
  doubleCanonical : canonical (Image.double.address base) = true
  doubleResume : canonical (resume base 0x285) = true
  modulusMatches : ∀ op, readWords (byteView cpu.mem) (poolRegion base op).base = modulusWords
  inverseMatches : cpu.mem.readSize .q ((poolRegion base .mul).base+48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  curveFirst : onCurve (decode (firstPoint cpu))
  curveSecond : onCurve (decodeAffine (secondPoint cpu))

def Call.Environment {base : Val} (c : Call base) := Crypto.X86_64.Environment (scopeAt base c.cpu)

structure Result {base : Val} (c : Call base) (out : Cpu) : Prop where
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  pc : out.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  stack : out.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, out.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : out.ms = none
  status : out.regs.get .rax = 0#64
  platform : platformState out = platformState c.cpu
  frame : ∀ p, (scopeAt base c.cpu).protected p → ¬(scopeAt base c.cpu).exclusive p →
    out.mem.read p = c.cpu.mem.read p

private theorem output_agrees {base : Val} (c : Call base) {m n : Mem}
    (cells : KeepsBorrowed (scopeAt base c.cpu) m.read n.read) :
    pointValue (byteView n) (layout c.cpu).destination = pointValue (byteView m) (layout c.cpu).destination := by
  let p := (layout c.cpu).destination
  have read (i : Fin 3) :
      Crypto.BlsFp2Mul.fieldValue (byteView n) (p+BitVec.ofNat 64 (48*(Fin.val i))) =
        Crypto.BlsFp2Mul.fieldValue (byteView m) (p+BitVec.ofNat 64 (48*(Fin.val i))) := by
    let area := slice (pointRegion p) (48*(Fin.val i)) 48
    have fits : 48*(Fin.val i)+48 ≤ (pointRegion p).bytes := by change _ ≤ 144; have := i.isLt; omega
    have valid := slice_valid _ _ _ c.outputValid fits (by decide : 0 < 48)
    apply congrArg Crypto.BlsFpNeg.Words.value
    apply read_field_agree _ valid
    intro addr hit
    have h := cells addr (.inr (.inl (slice_inside _ _ _ c.outputValid fits (by decide) _ hit)))
    simp only [byteView,Arm64.Memory.ofFn,h]
  have zero := read 0
  change Crypto.BlsFp2Mul.fieldValue (byteView n) (p+0#64) =
    Crypto.BlsFp2Mul.fieldValue (byteView m) (p+0#64) at zero
  rw [BitVec.add_zero] at zero
  exact Prod.ext zero (Prod.ext (read 1) (read 2))

private def clippedAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scopeAt base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scopeAt base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ r, (imageRegion base r).Contains p⟩

private def clipped {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu, authority := clippedAuthority c, pc := c.pc, live := c.live, code := c.code,
    codeExtent := c.codeExtent, codeRights := ?_, sourceValid := c.sourceValid,
    outputValid := c.outputValid, stackValid := c.stackValid, poolValid := c.poolValid, oneValid := c.oneValid,
    linkValid := c.linkValid, stackSource := c.stackSource, stackOutput := c.stackOutput,
    stackLink := c.stackLink, stackPool := c.stackPool, stackCode := c.stackCode,
    outLink := c.outLink, outPool := c.outPool, outOne := c.outOne, stackOne := c.stackOne, outCode := c.outCode, aliases := .inr (c.disjoint false), outputAffine := c.disjoint true,
    readSource := ?_, readStack := ?_, readPool := ?_, readOne := ?_, readLink := ?_, writeStack := ?_, writeOutput := ?_,
    alignedSource := c.alignedSource, alignedOutput := c.alignedOutput, alignedStack := c.alignedStack,
    returnCanonical := c.returnCanonical, calleeCanonical := c.calleeCanonical,
    resumeCanonical := c.resumeCanonical, canonicalInput := c.canonicalInput,
    oneMatches := c.oneMatches, doubleCanonical := c.doubleCanonical,
    doubleResume := c.doubleResume,
    modulusMatches := c.modulusMatches, inverseMatches := c.inverseMatches, scopeAuthority := ?_ }
  · intro r
    refine ⟨?_, ?_⟩
    · intro j hj
      obtain ⟨canonical, executable⟩ := c.codeExecutable r j hj
      exact ⟨canonical, executable, r, caller_region_contains_offset _ (c.codeExtent r) j hj⟩
    · rintro p ⟨_, r, code⟩ ⟨_, writable⟩
      exact writable.elim (fun h => c.outCode r p ⟨h,code⟩) (fun h => c.stackCode r p ⟨h,code⟩)
  · intro side p hp
    exact ⟨(c.readSource side p hp).1,(c.readSource side p hp).2,
      .inl (.inr (.inr (.inr (.inr ⟨⟨side,hp⟩,fun h => c.disjoint side p ⟨h,hp⟩⟩))))⟩
  · intro p hp
    exact ⟨(c.readStack p hp).1,(c.readStack p hp).2,.inr (.inr hp)⟩
  · intro op p hp
    exact ⟨(c.readPool op p hp).1,(c.readPool op p hp).2,.inl (.inr (.inl ⟨op,hp⟩))⟩
  · intro p hp
    exact ⟨(c.readOne p hp).1,(c.readOne p hp).2,.inl (.inr (.inr (.inl hp)))⟩
  · intro p hp
    exact ⟨(c.readLink p hp).1,(c.readLink p hp).2,.inl (.inr (.inr (.inr (.inl hp))))⟩
  · intro p hp
    exact ⟨(c.writeStack p hp).1,(c.writeStack p hp).2,.inr hp⟩
  · intro p hp
    exact ⟨(c.writeOutput p hp).1,(c.writeOutput p hp).2,.inl hp⟩
  · exact ⟨fun _ h => h.2,fun _ h => h.2,fun _ h => .inl (.inl h.2)⟩

/-- Interleaved native execution and its serial witness on the same complete caller state. -/
def Scheduled {base : Val} (c : Call base) (env : c.Environment) (events : List Event) (out : Cpu) : Prop :=
  LinkedSchedule (family base) c.authority env 0 c.cpu events out ∧
    ∃ serialOut, LinkedReplay (family base) c.authority c.cpu events serialOut ∧
      ∀ p, ¬(scopeAt base c.cpu).exclusive p → serialOut.mem.read p = c.cpu.mem.read p

private theorem checked {base : Val} (c : Call base) (env : c.Environment) :
    ∃ out events, Transcript (clipped c) events ∧
      Scheduled c env events out ∧ Result c out ∧
      ∀ e ∈ events, CallAccess (scopeAt base c.cpu) (ReportedAccess e.1 e.2.1 e.2.2) := by
  let small := clipped c
  obtain ⟨_,s,events,path,trace,serialResult⟩ := serial small
  have rights := path.borrowed_accesses small.scopeAuthority
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have full := Crypto.BlsG1Double.X86Replay.weaken subset path
  obtain ⟨mem,walk,data⟩ :=
    Crypto.BlsG1Double.X86Replay.schedule_owned full env rights (code_held small) 0 c.cpu.mem (KeepsBorrowed.refl _ _)
  have start : ({c.cpu with mem := c.cpu.mem} : Cpu) = c.cpu := by cases c.cpu; rfl
  change LinkedSchedule (family base) c.authority env 0 {c.cpu with mem := c.cpu.mem}
    events {s with mem := mem} at walk
  rw [start] at walk
  have frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.read p = c.cpu.mem.read p :=
    fun p away => path.keeps_unwritable p (fun h => away (small.scopeAuthority.write p h))
  exact ⟨_,events,trace,⟨walk,s,full,frame⟩,
    ⟨(output_agrees c data).trans serialResult.value,serialResult.caller.pc,serialResult.caller.stack,
      serialResult.caller.saved,serialResult.caller.live,serialResult.caller.status,path.keeps_platform,
      fun p held away => (data p held).trans (frame p away)⟩,rights⟩

/-- The serial path of the checked ambient call, including the full frame
    needed to compose it with a caller that keeps data in its own stack. -/
structure NativeRun {base : Val} (c : Call base) (events : List Event) (out : Cpu) : Prop where
  path : LinkedReplay (family base) c.authority c.cpu events out
  result : Result c out
  frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → out.mem.read p = c.cpu.mem.read p

private theorem native_run {base : Val} (c : Call base) :
    ∃ out events, Transcript (clipped c) events ∧ NativeRun c events out := by
  let small := clipped c
  obtain ⟨_,s,events,path,trace,serialResult⟩ := serial small
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have full := Crypto.BlsG1Double.X86Replay.weaken subset path
  have frame : ∀ p, ¬(scopeAt base c.cpu).exclusive p → s.mem.read p = c.cpu.mem.read p :=
    fun p away => path.keeps_unwritable p (fun h => away (small.scopeAuthority.write p h))
  exact ⟨s,events,trace,full,⟨serialResult.value,serialResult.caller.pc,serialResult.caller.stack,
      serialResult.caller.saved,serialResult.caller.live,serialResult.caller.status,path.keeps_platform,
      fun p _ h => frame p h⟩,frame⟩

theorem paired_native {base : Val} (a b : Call base) (same : SamePublic a.cpu b.cpu) :
    ∃ u v events, NativeRun a events u ∧ NativeRun b events v ∧
      events.length ≤ traceBound := by
  obtain ⟨u,e,traceA,runA⟩ := native_run a
  obtain ⟨v,f,traceB,runB⟩ := native_run b
  have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
    same
  rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
  exact ⟨u,v,e,runA,runB,transcript_count traceA⟩

def specification : BorrowedNative where
  State := Cpu
  Event := Event
  Call := Call
  Environment := Call.Environment
  Profile := fun _ => Event → Nat
  scope := fun {base} c => scopeAt base c.cpu
  accesses e := [ReportedAccess e.1 e.2.1 e.2.2]
  environmentAccess env := env.event
  permittedEnvironment env tick state := env.permitted tick state
  result := Result
  stepBound := fun _ => traceBound
  scheduled := Scheduled
  costed := fun c env profile events out cost => Scheduled c env events out ∧ cost = (events.map profile).sum
  samePublic a b := SamePublic a.cpu b.cpu

namespace bls_g1_add_affine

def requirements : Stateless.Requirements := specification.requirements

theorem equal : Stateless.Equal requirements := by
  refine specification.equal ?_ ?_ (fun _ _ => 1) (fun h => h.1)
  · intro base c env
    obtain ⟨out,events,trace,run,result,rights⟩ := checked c env
    exact ⟨out,events,run,(transcript_count trace),result,
      fun e he a ha => (List.mem_singleton.mp ha).symm ▸ rights e he⟩
  · intro base a b envA envB same _
    obtain ⟨outA,e,traceA,runA,_,_⟩ := checked a envA
    obtain ⟨outB,f,traceB,runB,_,_⟩ := checked b envB
    change SamePublic a.cpu b.cpu at same
    have sameInputs : SamePublic (clipped a).cpu (clipped b).cpu :=
      same
    rw [← transcript_public (clipped a) (clipped b) sameInputs traceA traceB] at runB
    exact ⟨outA,outB,e,_,⟨runA,rfl⟩,⟨runB,rfl⟩⟩

#print axioms equal

end bls_g1_add_affine
end Crypto.BlsG1AddAffine.X86_64.ADX.Ambient
