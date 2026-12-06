import Proofs.AES128GCMAE.X86HashPhase
import Proofs.AES128GCMAE.X86LengthSetup

namespace Crypto.AES128GCMAE.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.Poly1305.X86_64 (callerStack)
open Crypto.HMACSHA256 (regionSlice)
open Crypto.HMACSHA256.X86_64 (staticEvents)
open AES128GHASH.X86_64 (PublicArguments inputRegion count)

theorem common_workspace {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    wrapperStack a.cpu = wrapperStack b.cpu := by
  simp only [wrapperStack, callerStack, same.registers .rsp (by simp)]

set_option maxRecDepth 10500 in
theorem HashPhaseTrace.same_observations {base : Val} {a b : Invocation base} {site : HashSite}
    {s t outA outB : Cpu} {left right : List Event}
    (same : SamePublic a b) (src : inputRegion s = inputRegion t)
    (first : HashPhaseTrace a site s outA left) (second : HashPhaseTrace b site t outB right) : left = right := by
  obtain ⟨_, startA, windowA, obsA, doneA, inputA, stackA, pcA, nativeA, shapeA⟩ := first.replay
  obtain ⟨_, startB, windowB, obsB, doneB, inputB, stackB, pcB, nativeB, shapeB⟩ := second.replay
  subst outA
  subst outB
  let sChild := step site.call.instruction s
  let tChild := step site.call.instruction t
  have stack := common_workspace same
  have source : inputRegion sChild = inputRegion tChild := inputA.trans (src.trans inputB.symm)
  have values : PublicArguments sChild tChild := by
    refine ⟨windowA.accum.trans ((congrArg (· + 768#64) stack).trans windowB.accum.symm),
      windowA.key.trans ((congrArg (· + 704#64) stack).trans windowB.key.symm), congrArg Region.base source, ?_,
      windowA.stack.trans ((congrArg (· - 8#64) stack).trans windowB.stack.symm)⟩
    apply BitVec.eq_of_toNat_eq
    exact congrArg Region.bytes source
  have bodies := hashes_public a b startA startB windowA windowB values nativeA nativeB
  rw [shapeA, shapeB, bodies, CallSite.event, CallSite.event, pcA, pcB, stackA, stackB, stack]

def HashSite.input {base : Val} (call : Invocation base) : HashSite → Region
  | .aad => aadPayload call
  | .ciphertext => ciphertextPayload call
  | .lengths => lengthRegion call.cpu

def HashSite.setupEvents {base : Val} (call : Invocation base) : HashSite → List Event
  | .aad => staticEvents (wrapperPC base 0x133) associatedArgs (associatedAccesses (call.cpu.regs.get .rcx))
  | .ciphertext => staticEvents (wrapperPC base 0x156) authenticationArgs [[], [], [], [], []]
  | .lengths => staticEvents (wrapperPC base 0x175) lengthArgs (lengthAccesses (wrapperStack call.cpu) (call.cpu.regs.get .rcx))

structure AuthTrace {base : Val} (call : Invocation base) (site : HashSite) (out : Cpu) (events : List Event) : Prop where
  phase : ∃ s child, inputRegion s = site.input call ∧ HashPhaseTrace call site s out child ∧ events = site.setupEvents call ++ child

theorem AuthTrace.same_observations {base : Val} {a b : Invocation base} {site : HashSite}
    {outA outB : Cpu} {left right : List Event} (same : SamePublic a b)
    (first : AuthTrace a site outA left) (second : AuthTrace b site outB right) : left = right := by
  obtain ⟨s, phaseA, inputA, traceA, assembledA⟩ := first.phase
  obtain ⟨t, phaseB, inputB, traceB, assembledB⟩ := second.phase
  have shared : site.input a = site.input b := by
    cases site
    · simp only [HashSite.input, aadPayload, regionSlice, aadBuffer, same.registers .rcx (by simp), same.aadOffset, same.aadCount]
    · simp only [HashSite.input, ciphertextPayload, regionSlice, outputBuffer, same.registers .r8 (by simp), same.inputCount]
    · simp only [HashSite.input, lengthRegion, regionSlice, callStack, Crypto.HMACSHA256.stackRegion,
        same.registers .rsp (by simp)]
  rw [assembledA, assembledB, traceA.same_observations same (inputA.trans (shared.trans inputB.symm)) traceB]
  cases site <;> simp only [HashSite.setupEvents, same.registers .rcx (by simp), common_workspace same]

end Crypto.AES128GCMAE.X86_64
