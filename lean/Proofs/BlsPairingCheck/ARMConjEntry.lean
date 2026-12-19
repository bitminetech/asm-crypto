import Proofs.BlsPairingCheck.ARMTravel
import Proofs.BlsPairingCheck.ARMConjPair
import Proofs.BlsPairingCheck.Literal
import Proofs.BlsFinalExponentiation.ARMUnaryEntries

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

variable {f g : Fp12}

open Crypto.BlsFp12Conjugate.ARM64 (modulusRegion wrapperRegion calleeRegion)

structure ConjTable (base : Word) (l : Layout) (r : Region) (m : Arm64.Memory) : Prop where
  aligned : (modulusRegion base).base.toNat % 8 = 0
  wrapper : (wrapperRegion base).Valid
  callee : (calleeRegion base).Valid
  valid : (modulusRegion base).Valid
  code : ∀ p, (wrapperRegion base).Contains p → ¬internal l r p
  child : ∀ p, (calleeRegion base).Contains p → ¬internal l r p
  constant : ∀ p, (modulusRegion base).Contains p → ¬internal l r p
  reads : ∀ p, (modulusRegion base).Contains p → m.canRead p 1 = true
  value : readWords m (modulusRegion base).base = modulusWords

def ConjData (start : Arm64.State) (l : Layout) :=
  ConjTable (conjBase start.pc) l (stack start).full (memory start)

theorem ChildEntry.conj_invocation (h : ChildEntry start l i k .conj s)
    (data : ConjData start l) (v : Travel start l s)
    (input : Acc (memory s) l.temp f) :
    ∃ c : BlsFp12Conjugate.ARM64.AmbientInvocation (conjBase start.pc),
      c.cpu = s := by
  have a : ConjArgs l s := h.args
  have left : BlsFp12Conjugate.ARM64.sourceAddr s = l.temp := a.input
  have right : BlsFp12Conjugate.ARM64.targetAddr s = l.queue := a.output
  have top : BlsFp12Conjugate.ARM64.frameRegion s = stackRegion (stack start).child 96 := by
    rw [conj_stack,h.stack]
  have room : 96 ≤ (stack start).depth := by change 96 ≤ 3760;decide
  have g : Grants (record (BlsFp12Conjugate.ARM64.sourceAddr s)) (record (BlsFp12Conjugate.ARM64.targetAddr s))
      (BlsFp12Conjugate.ARM64.frameRegion s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
    rw [left,right,top]
    exact h.access.conj h.fits room
  have onStack (p : Word) (w : (BlsFp12Conjugate.ARM64.frameRegion s).Contains p) : internal l (stack start).full p := by
    rw [top] at w
    exact .inr (Stack.child_in h.fits room p w)
  have onResult (p : Word) (w : (record (BlsFp12Conjugate.ARM64.targetAddr s)).Contains p) :
      internal l (stack start).full p := by
    rw [right] at w
    exact .inl (h.access.frame.conjugate.inside p w)
  rw [← left] at input
  have canonical := BlsFinalExponentiation.ARM64.halves input.canonical
  have aligned := BlsFp12CyclotomicPow.ARM64.save_alignment s.sp
    (by simpa [Arm64.State.spAligned] using h.spAligned)
  exact ⟨⟨s,h.target,h.live,h.placed (.conj .wrapper),h.placed (.conj .callee),h.spAligned,
    aligned,h.link.symm ▸ h.returned,g.inputAligned,g.outputAligned,data.aligned,
    g.input,g.output,g.stack,data.wrapper,data.callee,data.valid,flip g.separate,
    flip g.inputStack,flip g.outputStack,
    fun p k => data.constant p k.2 (onStack p k.1),fun p k => data.constant p k.2 (onResult p k.1),
    fun p k => data.code p k.2 (onStack p k.1),fun p k => data.child p k.2 (onStack p k.1),
    fun p k => data.code p k.2 (onResult p k.1),fun p k => data.child p k.2 (onResult p k.1),
    canonical,(v.kept.literal data.valid rfl data.constant).trans data.value,
    g.readInput,g.writeOutput,g.readStack,g.writeStack,fun p hit => v.reads p (data.reads p hit)⟩,rfl⟩

#print axioms ChildEntry.conj_invocation

end Crypto.BlsPairingCheck.ARM64
