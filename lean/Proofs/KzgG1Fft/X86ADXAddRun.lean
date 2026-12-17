import Proofs.BlsG1Add.X86ADXAmbient

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 4800000

namespace Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft
open X86 Crypto.Baseline
open Crypto.BlsG1Add
open Crypto.BlsG1Add.X86_64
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

private def localAuthority {base : Val} (c : Call base) : Authority :=
  ⟨fun p => c.authority.readable p ∧ (scopeAt base c.cpu).protected p,
    fun p => c.authority.writable p ∧ (scopeAt base c.cpu).exclusive p,
    fun p => c.authority.executable p ∧ ∃ r, (imageRegion base r).Contains p⟩

def withinCall {base : Val} (c : Call base) : Invocation base := by
  refine {
    cpu := c.cpu, authority := localAuthority c, pc := c.pc, live := c.live, code := c.code,
    codeExtent := c.codeExtent, codeRights := ?_, sourceValid := c.sourceValid,
    outputValid := c.outputValid, stackValid := c.stackValid, poolValid := c.poolValid, oneValid := c.oneValid,
    linkValid := c.linkValid, stackSource := c.stackSource, stackOutput := c.stackOutput,
    stackLink := c.stackLink, stackPool := c.stackPool, stackCode := c.stackCode,
    outLink := c.outLink, outPool := c.outPool, outOne := c.outOne, stackOne := c.stackOne, outCode := c.outCode, aliases := fun side => .inr (c.disjoint side),
    readSource := ?_, readStack := ?_, readPool := ?_, readOne := ?_, readLink := ?_, writeStack := ?_, writeOutput := ?_,
    alignedSource := c.alignedSource, alignedOutput := c.alignedOutput, alignedStack := c.alignedStack,
    returnCanonical := c.returnCanonical, calleeCanonical := c.calleeCanonical,
    resumeCanonical := c.resumeCanonical, canonicalInput := c.canonicalInput,
    oneMatches := c.oneMatches, doubleCanonical := c.doubleCanonical,
    selectorCanonical := c.selectorCanonical, doubleResume := c.doubleResume, selectorResume := c.selectorResume,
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


variable {base : Val} {c d : Call base} {s t : Cpu} {es fs : List Event}

def cost := traceBound

structure Run (c : Call base) (es : List Event) (t : Cpu) : Prop where
  path : LinkedReplay (family base) c.authority c.cpu es t
  transcript : ∃ j, Transcript (withinCall c) j es
  value : pointValue (byteView t.mem) (layout c.cpu).destination =
    reference (firstPoint c.cpu) (secondPoint c.cpu)
  pc : t.rip = c.cpu.mem.readSize .q (linkRegion c.cpu).base
  sp : t.regs.get .rsp = c.cpu.regs.get .rsp+8#64
  saved : ∀ i : Fin 6, t.regs.get (savedReg i) = c.cpu.regs.get (savedReg i)
  live : t.ms = none
  frame : ∀ p, ¬(stackRegion c.cpu).Contains p → ¬(pointRegion (layout c.cpu).destination).Contains p →
    t.mem.read p = c.cpu.mem.read p

theorem Run.length (h : Run c es t) : es.length = cost := by
  obtain ⟨_,tr⟩ := h.transcript
  exact transcript_count tr

theorem Run.public (h : Run c es s) (g : Run d fs t) (same : SamePublic c.cpu d.cpu) : es = fs := by
  obtain ⟨_,tr⟩ := h.transcript
  obtain ⟨_,tr'⟩ := g.transcript
  have sameInputs : SamePublic (withinCall c).cpu (withinCall d).cpu :=
    ⟨same.pc,same.sp,same.first,same.second,same.dst,same.link⟩
  exact serial_public (withinCall c) (withinCall d) sameInputs tr tr'

theorem run (c : Call base) : ∃ t es, Run c es t := by
  let small := withinCall c
  obtain ⟨s,events,path,trace,serialResult⟩ := serial small
  have subset : Crypto.BlsFp6Mul.X86_64.Subset small.authority c.authority :=
    ⟨fun _ h => h.1,fun _ h => h.1,fun _ h => h.1⟩
  have full := Crypto.BlsG1Double.X86Replay.weaken subset path
  exact ⟨s,events,full,⟨s,trace⟩,serialResult.answer,serialResult.pc,serialResult.sp,
    serialResult.saved,serialResult.live,serialResult.frame⟩

#print axioms run
#print axioms Run.public
end Crypto.BlsG1Add.Standard.X86_64.ADX.Ambient.Fft
