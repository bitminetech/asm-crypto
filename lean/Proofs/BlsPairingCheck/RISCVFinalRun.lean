import Proofs.BlsPairingCheck.RISCVFinalEntry
import Proofs.BlsPairingCheck.RISCVMotion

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

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

open Crypto.BlsFp12Mul (values)
open Crypto.BlsFp12CyclotomicPow (oneValue)
variable {answer : Bool} {f : Fp12}

structure LastInput (l : Layout) (answer : Bool) (f : Fp12) (s : Crypto.RISCV64.CPU) : Prop where
  scan : Scan l answer [] (memory s) f []
  header : (memory s).read64 l.queue = 2888#64

theorem LastInput.dispatch (p : LastInput l answer f s) (a : Launched start sc l i n k .final s) :
    LastInput l answer f (Site.final.child start.pc s) := by
  have v := a.active.access.frame
  have w := v.work_window.part 1152 8 (by change _ ≤ 4608;decide) (by decide) (by decide)
  have d := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.scan.dispatch a.dispatch a.active.fits v,
    (keep_word (a := l.queue) (d.sub w.inside) w.valid).trans p.header⟩

structure ExpDone (start : Crypto.RISCV64.CPU) (l : Layout) (s t : Crypto.RISCV64.CPU) (answer : Bool) (f : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  acc : Acc (memory t) l.temp (EthLib.Cryptography.Bls.finalExponentiation f)
  value : values (memory t) l.temp = oneValue ↔ answer = true

theorem ChildEntry.final_done {base : Word} {c : BlsFinalExponentiation.RISCV64.Invocation base}
    (h : ChildEntry start sc l i k .final c.cpu) (p : LastInput l answer f c.cpu) (size : c.size = 2888)
    (r : BlsFinalExponentiation.RISCV64.NativeResult c t) : ExpDone start l c.cpu t answer f := by
  have a : FinalArgs l c.cpu := h.args
  exact ⟨returned_final r,a.impact size h.access.frame h.fits le_rfl h.stack r,
    exponentiated p.scan.acc (a.result size r),a.done size p.scan r⟩

theorem ChildEntry.paired_final (h : Related start other)
    (one : ChildEntry start sc l i k .final s) (two : ChildEntry other rc l i k .final t)
    (data : FinalData start sc l) (info : FinalData other rc l)
    (v : Travel start l s) (w : Travel other l t)
    (leftPerm : ∀ p, s.mem.perm p = start.mem.perm p) (rightPerm : ∀ p, t.mem.perm p = other.mem.perm p)
    (p : LastInput l answer f s) (q : LastInput l answer f t) :
    ∃ u z es, es.length ≤ BlsFinalExponentiation.RISCV64.stepBound ∧ Path start sc s es u ∧ Path other rc t es z ∧
      ExpDone start l s u answer f ∧ ExpDone other l t z answer f := by
  obtain ⟨a,ea,sa,pa⟩ := one.final_invocation data v leftPerm p.scan.acc p.header
  have aligned := two.final_invocation info w rightPerm q.scan.acc q.header
  rw [← h.pc] at aligned
  obtain ⟨b,eb,sb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.final_pair h a b (sa.trans sb.symm) pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.final_done p sa r,two.final_done q sb m⟩

theorem Before.final (h : Before start sc l i n k .final s) : Launched start sc l i n k .final s :=
  h.active.launch .final h.pc (setup_final h.ptrs)

theorem Before.exponentiate (h : Related start other)
    (one : Before start sc l i n k .final s) (two : Before other rc l i n k .final t)
    (data : FinalData start sc l) (info : FinalData other rc l)
    (leftPerm : ∀ p, s.mem.perm p = start.mem.perm p) (rightPerm : ∀ p, t.mem.perm p = other.mem.perm p)
    (p : LastInput l answer f s) (q : LastInput l answer f t) :
    ∃ u z es, es.length ≤ 7 + BlsFinalExponentiation.RISCV64.stepBound ∧
      After start sc l i n k .final s es u ∧ After other rc l i n k .final t es z ∧
      values (memory u) l.temp = values (memory z) l.temp ∧
      (values (memory u) l.temp = oneValue ↔ answer = true) ∧
      (values (memory z) l.temp = oneValue ↔ answer = true) := by
  have a := one.final
  have b := two.final
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_final h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel)
    (fun j => (a.path.permissions j).trans (leftPerm j)) (fun j => (b.path.permissions j).trans (rightPerm j))
    (p.dispatch a) (q.dispatch b)
  have x := a.after_call left r.returned r.impact
  have y := b.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.final.limit s) limit,
    x,y,Eq.trans r.acc (Eq.symm m.acc),r.value,m.value⟩

#print axioms LastInput.dispatch
#print axioms ChildEntry.final_done
#print axioms ChildEntry.paired_final
#print axioms Before.final
#print axioms Before.exponentiate

end Crypto.BlsPairingCheck.RISCV64
