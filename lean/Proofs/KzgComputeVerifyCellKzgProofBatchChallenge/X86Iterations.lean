import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.X86Round
import Proofs.KzgComputeVerifyCellKzgProofBatchChallenge.Memory

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 17000
namespace Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.X86_64 (byteView byteView_read64)

open Crypto.Baseline (Address Region Authority)
open Crypto.Keccak256 (byteLength)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)
open Crypto.X86_64 (Environment)
open Crypto.X86_64.Linked (LinkedSchedule)

open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.Baseline (AccessEvent EnvironmentAccess)

variable {base : Address} {s u v w : Cpu} {b : Buffers} {q : Request}
    {fixed : Region → Prop} {stk : Region} {j : Iteration} {k : Nat}
variable {auth : Authority} {adx : Bool}
variable {r d : Runtime base b q fixed adx auth} {tick : Nat} {es : Trace}

namespace Iteration
variable {i : Fin (j.size q)} {x y z t : Point} {f : Record}

inductive EndAt (r : Runtime base b q fixed adx auth) (j : Iteration) :
    Option (Fin (j.size q)) → Point → Prop
  | success {x : Point} (active : Active r x) (done : Working x.cpu b q q.m)
      (pos : Located base (afterBlock j.phase) x.cpu)
      (index : x.cpu.regs.get .rax = BitVec.ofNat 64 (j.phase.count q)) : EndAt r j none x
  | failure {x : Point} {i : Fin (j.size q)} (active : Active r x) (ready : b.Ready q)
      (pos : Located base (.leave j.site.error) x.cpu)
      (error : j.site.error.status (statusWord x.cpu) = j.failure) : EndAt r j (some i) x

abbrev Position (base : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) (adx : Bool) (auth : Authority) :=
  Runtime base b q fixed adx auth × Point

def sequence (base sp : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) (adx : Bool) (auth : Authority)
    (j : Iteration) : Scan (Position base b q fixed adx auth) Crypto.X86_64.Event (j.size q) where
  run tick x es y := x.1 = y.1 ∧ Travel x.1 tick x.2 es y.2 ∧
    HeldFrame x.1.start b x.2.cpu y.2.cpu
  atHead k x := x.1.top = sp ∧ AtTest x.1 j k x.2
  done result x := EndAt x.1 j result x.2
  ok := j.validItem q
  limit := cost adx
  exitCost := 3

variable {sp : Address}

theorem next (active : Active r x) (step : Step base b q j i x.cpu) (level : r.top = sp) :
    (sequence base sp b q fixed adx auth j).Next i (r,x) := by
  cases step with
  | success good head loc => exact .inl ⟨good,level,active,head,loc⟩
  | failure fail ready loc error => exact .inr ⟨fail,EndAt.failure active ready loc error⟩

theorem rules (base sp : Address) (b : Buffers) (q : Request) (fixed : Region → Prop) (adx : Bool) (auth : Authority)
    (j : Iteration) : (sequence base sp b q fixed adx auth j).Rules := by
  constructor
  · rintro tick ⟨r,x⟩ ⟨d,y⟩ ⟨e,z⟩ f g ⟨eq,first,h⟩ ⟨same,later,g⟩
    change r = d at eq
    change d = e at same
    subst d e
    exact ⟨rfl,first.join later,h.trans g⟩
  · rintro ta tb ⟨r,x⟩ ⟨d,y⟩ ⟨lr,a⟩ ⟨ld,o⟩
    change r.top = sp at lr
    change d.top = sp at ld
    change AtTest r j (j.size q) x at a
    change AtTest d j (j.size q) y at o
    obtain ⟨u,p,act,h,work,pc,i1⟩ := a.last ta
    obtain ⟨w,t,ok,g,data,loc,i2⟩ := o.last tb
    rw [lr] at p
    rw [ld] at t
    refine ⟨(r,u),(d,w),record (j.atTest base sp q (j.size q)),⟨rfl,Travel.wrap p,h⟩,⟨rfl,Travel.wrap t,g⟩,
      EndAt.success act work pc i1,EndAt.success ok data loc i2,?_⟩
    change (record _).length ≤ 3
    rw [record_length]
    cases j <;> simp [atTest,testEvents]
  · rintro i ta tb ⟨r,x⟩ ⟨d,y⟩ ⟨lr,a⟩ ⟨ld,o⟩
    change r.top = sp at lr
    change d.top = sp at ld
    obtain ⟨u,v,es,p,t,act,ok,h,g,one,two,bound⟩ := round_pair (j := j) (r := r) (d := d)
      (lr.trans ld.symm) i ta tb a o
    exact ⟨(r,u),(d,v),es,⟨rfl,p,h⟩,⟨rfl,t,g⟩,next act one lr,next ok two ld,bound⟩

theorem full_pair (level : r.top = d.top) (ta tb : Nat)
    (a : AtTest r j 0 x) (o : AtTest d j 0 y) :
    ∃ u v es verdict, Travel r ta x es u ∧ Travel d tb y es v ∧
      HeldFrame r.start b x.cpu u.cpu ∧ HeldFrame d.start b y.cpu v.cpu ∧ Scanned (j.validItem q) verdict ∧
      EndAt r j verdict u ∧ EndAt d j verdict v ∧ es.length ≤ j.size q * cost adx + 3 := by
  obtain ⟨⟨r',u⟩,⟨d',v⟩,es,verdict,⟨er,one,h⟩,⟨ed,two,g⟩,scanned,left,right,bound⟩ :=
    Scan.pair (rules base r.top b q fixed adx auth j) ta tb (s := (r,x)) (t := (d,y))
      ⟨rfl,a⟩ ⟨level.symm,o⟩
  change r = r' at er
  change d = d' at ed
  subst r' d'
  exact ⟨u,v,es,verdict,one,two,h,g,scanned,left,right,bound⟩

theorem EndAt.rejected (a : EndAt r j (some i) x) (before : j.prior q)
    (bad : Scanned (j.validItem q) (some i)) :
    Active r x ∧ Located base (.leave j.site.error) x.cpu ∧
      reference b.scratch.bytes q = (j.site.error.status (statusWord x.cpu),none) := by
  cases a with
  | failure active ready loc error =>
    rw [error]
    exact ⟨active,loc,(j.reject before bad).result ready⟩

#print axioms full_pair
#print axioms EndAt.rejected
end Iteration
end Crypto.Kzg.ComputeVerifyCellKzgProofBatchChallenge.X86_64
