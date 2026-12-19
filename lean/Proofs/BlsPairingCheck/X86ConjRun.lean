import Proofs.BlsPairingCheck.X86MulRun
import Proofs.BlsPairingCheck.X86ConjEntry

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

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {f g : Fp12}

structure Pending (l : Layout) (s : X86.Cpu) (f g : Fp12) : Prop where
  first : Acc (memory s) l.work f
  second : Acc (memory s) l.temp g

theorem Pending.dispatch (p : Pending l s f g) (a : Launched start auth l i n k .conj s) :
    Pending l (Site.conj.child start.rip s) f g := by
  have v := a.active.access.frame
  have work := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.first.keep v.acc (work.sub l.acc_in),p.second.keep v.temp (work.sub v.temp_in)⟩

structure ConjDone (start : X86.Cpu) (l : Layout) (s t : X86.Cpu) (f g : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  factors : Factors l t f g.conjugate

theorem ChildEntry.conj_done (h : ChildEntry start auth l i k .conj s) (p : Pending l s f g)
    (r : Returned s t ∧ BlsFp12Mul.values (memory t) l.queue =
      BlsFp12Conjugate.ethlibReference (BlsFp12Mul.element (memory s) l.temp) ∧
      Effect l.conjugate (BlsFp12Conjugate.X86_64.stack s) (memory s) (memory t)) :
    ConjDone start l s t f g := by
  have v := h.access.frame
  have room : 192 ≤ (stack start).depth := by change 192 ≤ 3624;decide
  have e := r.2.2
  rw [conj_stack,h.stack] at e
  have cover := e.expand (fun _ y => y) (Stack.child_in h.fits room)
  exact ⟨r.1,e.impact v h.fits room v.conjugate.inside,
    p.first.keep v.acc (cover.keep_acc v),conjugated p.second r.2.1⟩

theorem ChildEntry.paired_conj (h : Related start other)
    (one : ChildEntry start auth l i k .conj s) (two : ChildEntry other rights l i k .conj t)
    (data : ConjData start auth l) (info : ConjData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Pending l s f g) (q : Pending l t f g) :
    ∃ u z es, es.length ≤ 483 ∧ Path start auth s es u ∧ Path other rights t es z ∧
      ConjDone start l s u f g ∧ ConjDone other l t z f g := by
  obtain ⟨a,ea,pa⟩ := one.conj_invocation data v p.second
  have aligned := two.conj_invocation info w q.second
  rw [← h.pc] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.conj_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.conj_done p r,two.conj_done q m⟩

theorem Before.conj (h : Before start auth l i n k .conj s) : Launched start auth l i n k .conj s :=
  h.active.launch .conj h.pc (setup_conj h.ptrs h.active.live)

theorem After.next_mul (h : After start auth l i n k .conj s es t) (v : Travel start l s) :
    Before start auth l i n k .mul t :=
  ⟨h.active,h.toMotion.travel v,h.pc,h.ptrs⟩

theorem Before.conjugate (h : Related start other)
    (one : Before start auth l i n k .conj s) (two : Before other rights l i n k .conj t)
    (data : ConjData start auth l) (info : ConjData other rights l)
    (p : Pending l s f g) (q : Pending l t f g) :
    ∃ u z es, es.length ≤ 7 + 483 ∧
      After start auth l i n k .conj s es u ∧ After other rights l i n k .conj t es z ∧
      Factors l u f g.conjugate ∧ Factors l z f g.conjugate := by
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_conj h one.conj.ready two.conj.ready data info
    (one.conj.travel one.travel) (two.conj.travel two.travel) (p.dispatch one.conj) (q.dispatch two.conj)
  have x := one.conj.after_call left r.returned r.impact
  have y := two.conj.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.conj.limit start.rip s) limit,
    x,y,r.factors,m.factors⟩

def productBound := (7 + 483) + (7 + BlsFp12MulStandard.X86_64.instructionBound)

theorem Before.product (h : Related start other)
    (one : Before start auth l i n k .conj s) (two : Before other rights l i n k .conj t)
    (data : ConjData start auth l) (info : ConjData other rights l)
    (a : MulData start auth l) (b : MulData other rights l)
    (p : Pending l s f g) (q : Pending l t f g) :
    ∃ u z es, es.length ≤ productBound ∧
      After start auth l i n k .mul s es u ∧ After other rights l i n k .mul t es z ∧
      Acc (memory u) l.temp (f * g.conjugate) ∧ Acc (memory z) l.temp (f * g.conjugate) := by
  obtain ⟨r,m,front,lf,x,y,w,v⟩ := Before.conjugate h one two data info p q
  obtain ⟨u,z,back,lb,j,k',c,d⟩ :=
    Before.multiply h (x.next_mul one.travel) (y.next_mul two.travel) a b w v
  exact ⟨u,z,front ++ back,by rw [List.length_append];exact Nat.add_le_add lf lb,
    ⟨x.toMotion.append j.toMotion,j.pc,j.ptrs,j.row⟩,
    ⟨y.toMotion.append k'.toMotion,k'.pc,k'.ptrs,k'.row⟩,c,d⟩

#print axioms Pending.dispatch
#print axioms ChildEntry.conj_done
#print axioms ChildEntry.paired_conj
#print axioms Before.conj
#print axioms After.next_mul
#print axioms Before.conjugate
#print axioms Before.product

end Crypto.BlsPairingCheck.X86_64
