import Proofs.BlsG1InSubgroup.X86Return

namespace Crypto.BlsG1InSubgroup.X86_64

open X86
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG1Compress.X86_64 (wrapperEvents)
open Crypto.BlsFp2Mul (fieldValue)
open Crypto.BlsFp6Mul (fromFp)
open EthLib.Cryptography.Bls (G1)

set_option maxRecDepth 16000

def instructionBound (adx : Bool) : Nat :=
  comparisonCount adx + (Probe.sum.code.length + resultCode.length) + releaseCode.length

def ScalarImage (adx : Bool) (base : Val) (cpu : Cpu) : Prop :=
  match adx with
  | false => StandardScalar.ImageFacts base cpu
  | true => ADXScalar.ImageFacts base cpu

structure Caller (base : Val) where
  adx : Bool
  invocation : Invocation adx base
  scalarExtent : (scalarLiteralRegion base).Valid
  scalarBytes : ScalarLiteralLoaded base invocation.cpu
  scalarImage : ScalarImage adx base invocation.cpu
  fieldImage : FieldImage invocation
  beta : fieldValue (byteView invocation.cpu.mem) (betaRegion base).base = fromFp G1.beta

structure SamePublic {base : Val} (a b : Caller base) : Prop where
  profile : a.adx = b.adx
  stack : a.invocation.cpu.regs.get .rsp = b.invocation.cpu.regs.get .rsp
  point : a.invocation.cpu.regs.get .rdi = b.invocation.cpu.regs.get .rdi
  destination : a.invocation.cpu.regs.get .rsi = b.invocation.cpu.regs.get .rsi
  returnTarget : a.invocation.cpu.mem.readSize .q (a.invocation.cpu.regs.get .rsp) =
    b.invocation.cpu.mem.readSize .q (b.invocation.cpu.regs.get .rsp)

theorem completed_suffix {adx : Bool} {base : Val} {a b : Invocation adx base}
    {s t : Cpu} {events : List Event}
    (ctx : FieldContext a b) (dest : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (start : PairFieldState a b (matchedGate a) (matchedGate b) 561 10 s t events (comparisonCount adx)) :
    ∃ x y shared, shared.length = instructionBound adx ∧
      LinkedReplay (linkedFamily adx base) a.clipped a.cpu shared x ∧
      LinkedReplay (linkedFamily adx base) b.clipped b.cpu shared y ∧ NativeResult a x ∧ NativeResult b y := by
  obtain ⟨writeA,outA⟩ := boolean_write start.left start.first start.pcA ctx.imageA start.valuesA
  obtain ⟨writeB,outB⟩ := boolean_write start.right start.second start.pcB ctx.imageB start.valuesB
  have writePublic := written_public outA outB (start.pcA.trans start.pcB.symm)
    (by rw [start.first.stack,start.second.stack,ctx.stack])
    (by rw [start.first.destination,start.second.destination,dest]) start.first.live start.second.live
  rw [← writePublic] at writeB
  have prefixA := start.left.append writeA
  have prefixB := start.right.append writeB
  obtain ⟨returnA,resultA⟩ := caller_release prefixA outA
  obtain ⟨returnB,resultB⟩ := caller_release prefixB outB
  have returnPublic := release_public_events (outA.pc.trans outB.pc.symm)
    (by rw [outA.stack,outB.stack,ctx.stack]) outA.live outB.live
  rw [← returnPublic] at returnB
  exact ⟨_,_,_,by simp [writtenEvents,instructionBound,start.count,Nat.add_assoc],prefixA.append returnA,
    prefixB.append returnB,resultA,resultB⟩

theorem completed_invocations {adx : Bool} {base : Val} {a b : Invocation adx base}
    (ctx : FieldContext a b) (dest : a.cpu.regs.get .rsi = b.cpu.regs.get .rsi)
    (extent : (scalarLiteralRegion base).Valid)
    (sa : ScalarImage adx base a.cpu) (sb : ScalarImage adx base b.cpu)
    (la : ScalarLiteralLoaded base a.cpu) (lb : ScalarLiteralLoaded base b.cpu)
    (betaA : fieldValue (byteView a.cpu.mem) (betaRegion base).base = fromFp G1.beta)
    (betaB : fieldValue (byteView b.cpu.mem) (betaRegion base).base = fromFp G1.beta) :
    ∃ x y shared, shared.length = instructionBound adx ∧
      LinkedReplay (linkedFamily adx base) a.clipped a.cpu shared x ∧
      LinkedReplay (linkedFamily adx base) b.clipped b.cpu shared y ∧ NativeResult a x ∧ NativeResult b y := by
  have initialRun : ∃ x y shared, LinkedReplay (linkedFamily adx base) a.clipped a.cpu shared x ∧
      LinkedReplay (linkedFamily adx base) b.clipped b.cpu shared y ∧
      ScalarPrefixResult a x ∧ ScalarPrefixResult b y ∧ shared.length = scalarPrefixCount adx := by
    cases adx
    · exact StandardScalar.scalar_prefix_pair a b ctx.stack ctx.point extent sa sb la lb
    · exact ADXScalar.scalar_prefix_pair a b ctx.stack ctx.point extent sa sb la lb
  obtain ⟨_,_,_,pathA,pathB,doneA,doneB,count⟩ := initialRun
  obtain ⟨_,_,_,fields⟩ := comparison_fields_pair ctx pathA pathB doneA doneB count betaA betaB
  exact completed_suffix ctx dest fields

theorem completed_pair {base : Val} (a b : Caller base) (same : SamePublic a b) :
    ∃ x y shared, shared.length = instructionBound a.adx ∧
      LinkedReplay (linkedFamily a.adx base) a.invocation.clipped a.invocation.cpu shared x ∧
      LinkedReplay (linkedFamily b.adx base) b.invocation.clipped b.invocation.cpu shared y ∧
      NativeResult a.invocation x ∧ NativeResult b.invocation y := by
  obtain ⟨adxA,invA,extentA,bytesA,imageA,fieldA,betaA⟩ := a
  obtain ⟨adxB,invB,_,bytesB,imageB,fieldB,betaB⟩ := b
  have profile : adxA = adxB := same.profile
  subst adxB
  exact completed_invocations ⟨fieldA,fieldB,same.stack,same.point⟩ same.destination
    extentA imageA imageB bytesA bytesB betaA betaB

#print axioms completed_pair

end Crypto.BlsG1InSubgroup.X86_64
