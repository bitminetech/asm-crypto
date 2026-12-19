import Proofs.BlsPairingCheck.RISCVMulTable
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

open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {f g : Fp12}

structure MulData (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) : Prop where
  table : ∀ s : Crypto.RISCV64.CPU, s.pc = mulBase start.pc → MulTable start s sc l
  ram : RAM l (stack start)
  cover : ∀ p, borrowed l (stack start).full p → sc.protected p
  reads : ∀ s : CPU, s.pc = mulBase start.pc → ∀ p, BlsFp12MulStandard.RISCV64.constants s p → start.mem.canRead p 1 = true

theorem ChildEntry.mul_invocation (h : ChildEntry start sc l i k .mul s)
    (data : MulData start sc l) (v : Travel start l s)
    (left : Acc (memory s) l.work f) (right : Acc (memory s) l.queue g) :
    ∃ c : BlsFp12MulStandard.RISCV64.Invocation (mulBase start.pc), c.cpu = s ∧ c.ambient = sc := by
  exact h.mul_call left right (data.table s h.target) v.kept data.ram data.cover
    (fun p hit => v.reads p (data.reads s h.target p hit))

structure Factors (l : Layout) (s : Crypto.RISCV64.CPU) (f g : Fp12) : Prop where
  first : Acc (memory s) l.work f
  second : Acc (memory s) l.queue g

theorem Factors.dispatch (p : Factors l s f g) (a : Launched start sc l i n k .mul s) :
    Factors l (Site.mul.child start.pc s) f g := by
  have v := a.active.access.frame
  have work := dispatch_work a.dispatch a.active.fits v
  exact ⟨p.first.keep v.acc (work.sub l.acc_in),p.second.keep v.conjugate.valid (work.sub v.conjugate.inside)⟩

structure MulDone (start : Crypto.RISCV64.CPU) (l : Layout) (s t : Crypto.RISCV64.CPU) (f g : Fp12) : Prop where
  returned : Returned s t
  impact : Impact l (stack start) (memory s) (memory t)
  value : Acc (memory t) l.temp (f * g)

theorem ChildEntry.mul_done {base : Word} {c : BlsFp12MulStandard.RISCV64.Invocation base}
    (h : ChildEntry start sc l i k .mul c.cpu) (p : Factors l c.cpu f g)
    (r : BlsFp12MulStandard.RISCV64.SerialResult c t) : MulDone start l c.cpu t f g := by
  have a : MulArgs l c.cpu := h.args
  exact ⟨returned_mul r,a.impact h.access.frame h.fits (by change 3104 ≤ 3840;decide) h.stack r,
    multiplied p.first p.second (a.value r)⟩

theorem ChildEntry.paired_mul (h : Related start other)
    (one : ChildEntry start sc l i k .mul s) (two : ChildEntry other rc l i k .mul t)
    (data : MulData start sc l) (info : MulData other rc l)
    (v : Travel start l s) (w : Travel other l t)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ BlsFp12MulStandard.RISCV64.instructionBound ∧
      Path start sc s es u ∧ Path other rc t es z ∧
      MulDone start l s u f g ∧ MulDone other l t z f g := by
  obtain ⟨a,ea,pa⟩ := one.mul_invocation data v p.first p.second
  have aligned := two.mul_invocation info w q.first q.second
  rw [← h.pc] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,m⟩ :=
    Entered.mul_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.mul_done p r,two.mul_done q m⟩

theorem Before.mul (h : Before start sc l i n k .mul s) : Launched start sc l i n k .mul s :=
  h.active.launch .mul h.pc (setup_mul h.ptrs)

theorem Before.multiply (h : Related start other)
    (one : Before start sc l i n k .mul s) (two : Before other rc l i n k .mul t)
    (data : MulData start sc l) (info : MulData other rc l)
    (p : Factors l s f g) (q : Factors l t f g) :
    ∃ u z es, es.length ≤ 7 + BlsFp12MulStandard.RISCV64.instructionBound ∧
      After start sc l i n k .mul s es u ∧ After other rc l i n k .mul t es z ∧
      Acc (memory u) l.temp (f * g) ∧ Acc (memory z) l.temp (f * g) := by
  obtain ⟨u,z,es,limit,left,right,r,m⟩ := ChildEntry.paired_mul h one.mul.ready two.mul.ready data info
    (one.mul.travel one.travel) (two.mul.travel two.travel) (p.dispatch one.mul) (q.dispatch two.mul)
  have x := one.mul.after_call left r.returned r.impact
  have y := two.mul.after_call right m.returned m.impact
  rw [← Before.events h one two] at y
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.mul.limit s) limit,
    x,y,r.value,m.value⟩

#print axioms ChildEntry.mul_invocation
#print axioms Factors.dispatch
#print axioms ChildEntry.mul_done
#print axioms ChildEntry.paired_mul
#print axioms Before.mul
#print axioms Before.multiply

end Crypto.BlsPairingCheck.RISCV64
