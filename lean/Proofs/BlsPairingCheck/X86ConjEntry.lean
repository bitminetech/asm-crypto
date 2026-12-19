import Proofs.BlsPairingCheck.X86Travel
import Proofs.BlsPairingCheck.X86ConjPair
import Proofs.BlsPairingCheck.Literal
import Proofs.BlsFinalExponentiation.X86UnaryEntries

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {f g : Fp12}

theorem Placed.conj_exec (h : Placed start s auth)
    (pc : s.rip = conjBase start.rip) (j : BlsFp12Conjugate.X86_64.Image)
    (p : Word) (hit : (BlsFp12Conjugate.X86_64.codeRegion s j).Contains p) :
    canonical p = true ∧ auth.executable p := by
  change (j.address s).toNat ≤ p.toNat ∧ p.toNat < (j.address s).toNat + byteLength j.bytes at hit
  let n := p.toNat - (j.address s).toNat
  have eq : j.address s + BitVec.ofNat 64 n = p := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (show n < 2^64 by unfold n;omega)]
    rw [Nat.add_sub_of_le hit.1,Nat.mod_eq_of_lt p.isLt]
  have ex : Crypto.X86_64.Linked.CodeAuthority j.bytes (j.address s) auth := by
    rw [conj_address pc]
    exact h.execute (.conj j)
  exact eq ▸ ex.code n (by unfold n;omega)

structure ConjTable (start s : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  data : BlsFinalExponentiation.X86_64.ConjugateTables s start.mem
  valid : ∀ j, (BlsFp12Conjugate.X86_64.codeRegion s j).Valid
  code : ∀ j p, (BlsFp12Conjugate.X86_64.codeRegion s j).Contains p → ¬internal l (stack start).full p
  constant : ∀ p, (BlsFp12Conjugate.X86_64.constants s).Contains p → ¬internal l (stack start).full p
  reads : ∀ p, (BlsFp12Conjugate.X86_64.constants s).Contains p → CanRead auth p

def ConjData (start : X86.Cpu) (auth : Authority) (l : Layout) :=
  ∀ s : X86.Cpu, s.rip = conjBase start.rip → ConjTable start s auth l

theorem ChildEntry.conj_invocation (h : ChildEntry start auth l i k .conj s)
    (data : ConjData start auth l) (v : Travel start l s)
    (input : Acc (memory s) l.temp f) :
    ∃ c : BlsFp12Conjugate.X86_64.Invocation (conjBase start.rip),
      c.cpu = s ∧ Subset c.borrowed auth := by
  have a : ConjArgs l s := h.args
  have left : BlsFp12Conjugate.X86_64.input s = l.temp := a.input
  have right : BlsFp12Conjugate.X86_64.output s = l.queue := a.output
  have top : BlsFp12Conjugate.X86_64.stack s = stackRegion (stack start).child 192 := by
    rw [conj_stack,h.stack]
  have room : 192 ≤ (stack start).depth := by change 192 ≤ 3624;decide
  have g : Grants (record (BlsFp12Conjugate.X86_64.input s)) (record (BlsFp12Conjugate.X86_64.output s))
      (BlsFp12Conjugate.X86_64.stack s) (CanRead auth) (CanWrite auth) := by
    rw [left,right,top]
    exact h.access.conj h.fits room
  have onStack (p : Word) (w : (BlsFp12Conjugate.X86_64.stack s).Contains p) : internal l (stack start).full p := by
    rw [top] at w
    exact .inr (Stack.child_in h.fits room p w)
  have onResult (p : Word) (w : (record (BlsFp12Conjugate.X86_64.output s)).Contains p) :
      internal l (stack start).full p := by
    rw [right] at w
    exact .inl (h.access.frame.conjugate.inside p w)
  rw [← left] at input
  have canonical := BlsFinalExponentiation.ARM64.halves input.canonical
  have pc : s.rip = conjBase start.rip := h.target
  have d := data s pc
  have t := d.data
  have modulus := (v.kept.literal t.constantsValid rfl d.constant).trans t.modulus
  have slot : BlsFp12Conjugate.X86_64.outerLink s = (stack start).returnSlot := by
    rw [BlsFp12Conjugate.X86_64.outerLink,h.stack]
    rfl
  have link : (BlsFp12Conjugate.X86_64.stack s).Disjoint (BlsFp12Conjugate.X86_64.outerLink s) := by
    rw [slot,top];exact Stack.child_link h.fits room
  have outLink : (record (BlsFp12Conjugate.X86_64.output s)).Disjoint
      (BlsFp12Conjugate.X86_64.outerLink s) := by
    rw [right,slot]
    exact fun p k => h.access.frame.scratchStack p ⟨Stack.link_in h.fits p k.2,h.access.frame.conjugate.inside p k.1⟩
  refine ⟨⟨s,pc,⟨h.live,t.callTarget,t.childTargets,t.childLinks,t.resumeCanonical,?_,
    g.input,g.output,g.stack,by rw [slot];exact Stack.link_valid h.fits,t.constantsValid,
    flip g.separate,flip g.inputStack,flip g.outputStack,link,
    fun p k => d.constant p k.2 (onStack p k.1),outLink,
    fun p k => d.constant p k.2 (onResult p k.1),canonical,modulus⟩,
    auth,?_,h.placed.conj_exec pc,⟨g.readInput,g.writeOutput,g.readStack,g.writeStack,?_,d.reads⟩,
    d.valid,fun j p k => d.code j p k.2 (onResult p k.1),
    fun j p k => d.code j p k.2 (onStack p k.1),by rw [h.stack];exact h.aligned,
    g.outputAligned,g.inputAligned,t.poolAligned⟩,rfl,⟨fun _ a => a.1,fun _ a => a.1,fun _ a => a.1⟩⟩
  · change X86.canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
    rw [h.link];exact h.returned
  · intro j
    rw [conj_address pc]
    exact h.placed.image (.conj j)
  · rw [slot]
    exact (h.access.stack (Stack.link_in h.fits)).1

#print axioms Placed.conj_exec
#print axioms ChildEntry.conj_invocation

end Crypto.BlsPairingCheck.X86_64
