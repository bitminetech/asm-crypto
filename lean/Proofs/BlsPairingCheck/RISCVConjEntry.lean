import Proofs.BlsPairingCheck.RISCVTravel
import Proofs.BlsPairingCheck.RISCVConjPair
import Proofs.BlsPairingCheck.Literal
import Proofs.BlsFinalExponentiation.RISCVUnaryEntries

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsMillerLoop (flip)
open Crypto.HMACSHA256 (stackRegion)
open Crypto.BlsFpNeg (modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {f g : Fp12}

structure ConjTable (start s : Crypto.RISCV64.CPU) (l : Layout) : Prop where
  data : BlsFinalExponentiation.RISCV64.ConjugateTables s start.mem
  valid : ∀ j, (BlsFp12Conjugate.RISCV64.codeRegion s j).Valid
  code : ∀ j p, (BlsFp12Conjugate.RISCV64.codeRegion s j).Contains p → ¬internal l (stack start).full p
  constant : ∀ p, (BlsFp12Conjugate.RISCV64.constants s).Contains p → ¬internal l (stack start).full p
  reads : ∀ p, (BlsFp12Conjugate.RISCV64.constants s).Contains p → start.mem.canRead p 1 = true

def ConjData (start : Crypto.RISCV64.CPU) (l : Layout) :=
  ∀ s : Crypto.RISCV64.CPU, s.pc = conjBase start.pc → ConjTable start s l

theorem ChildEntry.conj_invocation (h : ChildEntry start sc l i k .conj s)
    (data : ConjData start l) (v : Travel start l s)
    (input : Acc (memory s) l.temp f) :
    ∃ c : BlsFp12Conjugate.RISCV64.AmbientInvocation (conjBase start.pc),
      c.cpu = s := by
  have a : ConjArgs l s := h.args
  have left : BlsFp12Conjugate.RISCV64.input s = l.temp := a.input
  have right : BlsFp12Conjugate.RISCV64.output s = l.queue := a.output
  have top : BlsFp12Conjugate.RISCV64.stack s = stackRegion (stack start).child 336 := by
    rw [conj_stack,h.stack]
  have room : 336 ≤ (stack start).depth := by change 336 ≤ 3840;decide
  have g : Grants (record (BlsFp12Conjugate.RISCV64.input s)) (record (BlsFp12Conjugate.RISCV64.output s))
      (BlsFp12Conjugate.RISCV64.stack s) (fun p => s.mem.canRead p 1 = true) (fun p => s.mem.canWrite p 1 = true) := by
    rw [left,right,top]
    exact h.access.conj h.fits room
  have onStack (p : Word) (w : (BlsFp12Conjugate.RISCV64.stack s).Contains p) : internal l (stack start).full p := by
    rw [top] at w
    exact .inr (Stack.child_in h.fits room p w)
  have onResult (p : Word) (w : (record (BlsFp12Conjugate.RISCV64.output s)).Contains p) :
      internal l (stack start).full p := by
    rw [right] at w
    exact .inl (h.access.frame.conjugate.inside p w)
  rw [← left] at input
  have canonical := BlsFinalExponentiation.ARM64.halves input.canonical
  have pc : s.pc = conjBase start.pc := h.target
  have d := data s pc
  have t := d.data
  have modulus := (v.kept.literal t.constantsValid rfl d.constant).trans t.modulus
  have mapped : BlsFp12Conjugate.RISCV64.Placed s s := by
    refine ⟨fun j => ?_,fun j => ?_,fun j => ?_⟩
    · rw [conj_address pc];exact h.placed.image (.conj j)
    · rw [conj_address pc];exact h.placed.exec (.conj j)
    · rw [conj_address pc];exact h.placed.even (.conj j)
  exact ⟨⟨s,pc,⟨mapped.even .wrapper,h.link.symm ▸ h.returned,
    g.input,g.output,g.stack,t.constantsValid,flip g.separate,flip g.inputStack,flip g.outputStack,
    fun p k => d.constant p k.2 (onStack p k.1),fun p k => d.constant p k.2 (onResult p k.1),
    canonical,modulus⟩,mapped,d.valid,fun j p k => d.code j p k.2 (onResult p k.1),
    fun j p k => d.code j p k.2 (onStack p k.1),g.inputAligned,t.poolAligned,g.outputAligned,
    BlsFinalExponentiation.RISCV64.stack_align (p := s.reg 2) (n := 336) (by rw [h.stack];exact h.aligned) (by decide),
    g.readInput,fun p hit => v.reads p (d.reads p hit),g.readStack,g.writeOutput,g.writeStack⟩,rfl⟩

#print axioms ChildEntry.conj_invocation

end Crypto.BlsPairingCheck.RISCV64
