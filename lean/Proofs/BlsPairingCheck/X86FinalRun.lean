import Proofs.BlsPairingCheck.X86FinalEntry
import Proofs.BlsPairingCheck.X86Motion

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

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)
variable {answer : Bool} {f : Fp12}

structure LastInput (l : Layout) (answer : Bool) (f : Fp12) (s : X86.Cpu) : Prop where
  scan : Scan l answer [] (memory s) f []
  header : (memory s).read64 l.queue = 2888#64

theorem LastInput.dispatch (p : LastInput l answer f s) (a : Launched start auth l i n k .final s) :
    LastInput l answer f (Site.final.child start.rip s) := by
  have v := a.active.access.frame
  have w := v.work_window.part 1152 8 (by change _ ≤ 4608;decide) (by decide) (by decide)
  have d := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.scan.dispatch a.dispatch a.active.fits v,
    (keep_word (a := l.queue) (d.sub w.inside) w.valid).trans p.header⟩

structure ExpDone (start : X86.Cpu) (l : Layout) (s t : X86.Cpu) (answer : Bool) (f : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  acc : Acc (memory t) l.temp (EthLib.Cryptography.Bls.finalExponentiation f)
  value : values (memory t) l.temp = oneValue ↔ answer = true

theorem ChildEntry.final_done {base : Word} {c : BlsFinalExponentiation.X86_64.Invocation base}
    (h : ChildEntry start auth l i k .final c.cpu) (p : LastInput l answer f c.cpu) (size : c.size = 2888)
    (r : BlsFinalExponentiation.X86_64.NativeResult c t) : ExpDone start l c.cpu t answer f := by
  have a : FinalArgs l c.cpu := h.args
  exact ⟨returned_final r,a.impact size h.access.frame h.fits le_rfl h.stack r,
    exponentiated p.scan.acc (a.result size r),a.done size p.scan r⟩

theorem ChildEntry.paired_final (h : Related start other)
    (one : ChildEntry start auth l i k .final s) (two : ChildEntry other rights l i k .final t)
    (data : FinalData start auth l) (info : FinalData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (p : LastInput l answer f s) (q : LastInput l answer f t) :
    ∃ u z es, es.length ≤ BlsFinalExponentiation.X86_64.traceBound ∧ Path start auth s es u ∧ Path other rights t es z ∧
      ExpDone start l s u answer f ∧ ExpDone other l t z answer f := by
  obtain ⟨a,ea,sa,pa⟩ := one.final_invocation data v p.scan.acc p.header
  have aligned := two.final_invocation info w q.scan.acc q.header
  rw [← h.pc] at aligned
  obtain ⟨b,eb,sb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.final_pair h a b (sa.trans sb.symm) pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.final_done p sa r,two.final_done q sb m⟩

theorem Before.final (h : Before start auth l i n k .final s) : Launched start auth l i n k .final s :=
  h.active.launch .final h.pc (setup_final h.ptrs h.active.live)

theorem Before.exponentiate (h : Related start other)
    (one : Before start auth l i n k .final s) (two : Before other rights l i n k .final t)
    (data : FinalData start auth l) (info : FinalData other rights l)
    (p : LastInput l answer f s) (q : LastInput l answer f t) :
    ∃ u z es, es.length ≤ 7 + BlsFinalExponentiation.X86_64.traceBound ∧
      After start auth l i n k .final s es u ∧ After other rights l i n k .final t es z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  have a := one.final
  have b := two.final
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_final h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel)
    (p.dispatch a) (q.dispatch b)
  have x := a.after_call left r.returned r.impact
  have y := b.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.final.limit start.rip s) limit,
    x,y,Eq.trans r.acc (Eq.symm m.acc),r.value,m.value⟩

#print axioms LastInput.dispatch
#print axioms ChildEntry.final_done
#print axioms ChildEntry.paired_final
#print axioms Before.final
#print axioms Before.exponentiate

end Crypto.BlsPairingCheck.X86_64
