import Proofs.BlsPairingCheck.ARMMulTable
import Proofs.BlsPairingCheck.ARMMotion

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

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Arm64.State}

variable {f g : Fp12}

structure Factors (l : Layout) (s : Arm64.State) (f g : Fp12) : Prop where
  first : Acc (memory s) l.work f
  second : Acc (memory s) l.queue g

theorem Factors.dispatch (p : Factors l s f g) (a : Launched start l i n k .mul s) :
    Factors l (Site.mul.child start.pc s) f g := by
  have v := a.active.access.frame
  have work := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.first.keep v.acc (work.sub l.acc_in),p.second.keep v.conjugate.valid (work.sub v.conjugate.inside)⟩

structure MulDone (start : Arm64.State) (l : Layout) (s t : Arm64.State) (f g : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  value : Acc (memory t) l.temp (f * g)

theorem ChildEntry.mul_done {base : Word} {c : BlsFp12MulStandard.ARM64.Invocation base}
    (h : ChildEntry start l i k .mul c.cpu) (p : Factors l c.cpu f g)
    (r : BlsFp12MulStandard.ARM64.SerialResult c t) : MulDone start l c.cpu t f g := by
  have a : MulArgs l c.cpu := h.args
  exact ⟨returned_mul r,a.impact h.access.frame h.fits (by change 2992 ≤ 3760;decide) h.stack r,
    multiplied p.first p.second (a.value r)⟩

theorem ChildEntry.paired_mul (h : Related start other)
    (one : ChildEntry start l i k .mul s) (two : ChildEntry other l i k .mul t)
    (data : MulData start l) (info : MulData other l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ BlsFp12MulStandard.ARM64.instructionBound ∧
      Path start.pc s es u ∧ Path other.pc t es z ∧
      MulDone start l s u f g ∧ MulDone other l t z f g := by
  obtain ⟨a,ea⟩ := one.mul_invocation data v p.first p.second
  have aligned := two.mul_invocation info w q.first q.second
  rw [← h.pc] at aligned
  obtain ⟨b,eb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.mul_pair h a b one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.mul_done p r,two.mul_done q m⟩

theorem Before.mul (h : Before start l i n k .mul s) : Launched start l i n k .mul s :=
  h.active.launch .mul h.pc (setup_mul h.ptrs)

theorem Before.multiply (h : Related start other)
    (one : Before start l i n k .mul s) (two : Before other l i n k .mul t)
    (data : MulData start l) (info : MulData other l)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ 7 + BlsFp12MulStandard.ARM64.instructionBound ∧
      After start l i n k .mul s es u ∧ After other l i n k .mul t es z ∧
      Acc (memory u) l.temp (f * g) ∧ Acc (memory z) l.temp (f * g) := by
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_mul h one.mul.ready two.mul.ready data info
    (one.mul.travel one.travel) (two.mul.travel two.travel) (p.dispatch one.mul) (q.dispatch two.mul)
  have x := one.mul.after_call left r.returned r.impact
  have y := two.mul.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.mul.limit s) limit,
    x,y,r.value,m.value⟩

#print axioms Factors.dispatch
#print axioms ChildEntry.mul_done
#print axioms ChildEntry.paired_mul
#print axioms Before.mul
#print axioms Before.multiply

end Crypto.BlsPairingCheck.ARM64
