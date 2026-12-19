import Proofs.BlsPairingCheck.X86MulTable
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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {f g : Fp12}

structure MulData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  table : ∀ s : X86.Cpu, s.rip = mulBase start.rip → MulTable start s auth l
  wx : ∀ p, auth.executable p → ¬auth.writable p

theorem ChildEntry.mul_invocation (h : ChildEntry start auth l i k .mul s)
    (data : MulData start auth l) (v : Travel start l s)
    (left : Acc (memory s) l.work f) (right : Acc (memory s) l.queue g) :
    ∃ c : BlsFp12MulStandard.X86_64.Invocation (mulBase start.rip), c.cpu = s ∧ Subset c.authority auth := by
  obtain ⟨c,eq,a⟩ := h.mul_call left right (data.table s h.target) v.kept data.wx
  exact ⟨c,eq,by rw [a];exact BlsFp6Mul.X86_64.restriction_subset _ _⟩

structure Factors (l : Layout) (s : X86.Cpu) (f g : Fp12) : Prop where
  first : Acc (memory s) l.work f
  second : Acc (memory s) l.queue g

theorem Factors.dispatch (p : Factors l s f g) (a : Launched start auth l i n k .mul s) :
    Factors l (Site.mul.child start.rip s) f g := by
  have v := a.active.access.frame
  have work := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.first.keep v.acc (work.sub l.acc_in),p.second.keep v.conjugate.valid (work.sub v.conjugate.inside)⟩

structure MulDone (start : X86.Cpu) (l : Layout) (s t : X86.Cpu) (f g : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  value : Acc (memory t) l.temp (f * g)

theorem ChildEntry.mul_done {base : Word} {c : BlsFp12MulStandard.X86_64.Invocation base}
    (h : ChildEntry start auth l i k .mul c.cpu) (p : Factors l c.cpu f g)
    (r : BlsFp12MulStandard.X86_64.SerialResult c t) : MulDone start l c.cpu t f g := by
  have a : MulArgs l c.cpu := h.args
  exact ⟨returned_mul r,a.impact h.access.frame h.fits (by change 2920 ≤ 3624;decide) h.stack r,
    multiplied p.first p.second (a.value r)⟩

theorem ChildEntry.paired_mul (h : Related start other)
    (one : ChildEntry start auth l i k .mul s) (two : ChildEntry other rights l i k .mul t)
    (data : MulData start auth l) (info : MulData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ BlsFp12MulStandard.X86_64.instructionBound ∧
      Path start auth s es u ∧ Path other rights t es z ∧
      MulDone start l s u f g ∧ MulDone other l t z f g := by
  obtain ⟨a,ea,pa⟩ := one.mul_invocation data v p.first p.second
  have aligned := two.mul_invocation info w q.first q.second
  rw [← h.pc] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.mul_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.mul_done p r,two.mul_done q m⟩

theorem Before.mul (h : Before start auth l i n k .mul s) : Launched start auth l i n k .mul s :=
  h.active.launch .mul h.pc (setup_mul h.ptrs h.active.live)

theorem Before.multiply (h : Related start other)
    (one : Before start auth l i n k .mul s) (two : Before other rights l i n k .mul t)
    (data : MulData start auth l) (info : MulData other rights l)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ 7 + BlsFp12MulStandard.X86_64.instructionBound ∧
      After start auth l i n k .mul s es u ∧ After other rights l i n k .mul t es z ∧
      Acc (memory u) l.temp (f * g) ∧ Acc (memory z) l.temp (f * g) := by
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_mul h one.mul.ready two.mul.ready data info
    (one.mul.travel one.travel) (two.mul.travel two.travel) (p.dispatch one.mul) (q.dispatch two.mul)
  have x := one.mul.after_call left r.returned r.impact
  have y := two.mul.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.mul.limit start.rip s) limit,
    x,y,r.value,m.value⟩

#print axioms ChildEntry.mul_invocation
#print axioms Factors.dispatch
#print axioms ChildEntry.mul_done
#print axioms ChildEntry.paired_mul
#print axioms Before.mul
#print axioms Before.multiply

end Crypto.BlsPairingCheck.X86_64
