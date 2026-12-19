import Proofs.BlsPairingCheck.X86Route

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
open Crypto.BlsFp12CyclotomicPow.X86_64 (observations Grants)
open Crypto.KzgBitReversal.X86_64 (immediate)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)

omit [FeatureProfile] in
theorem Route.public (r : Route) (pc : s.rip = t.rip)
    (ls : s.ms = none) (lt : t.ms = none)
    (_a : Preserved s (execute r.ops s)) (_b : Preserved t (execute r.ops t))
    (_dest : (execute r.ops s).rip = (execute r.ops t).rip) :
    r.trace s = r.trace t := by
  cases s
  cases t
  simp only at pc ls lt
  subst_vars
  cases r <;> rfl

structure Routed (l : Layout) (base : Word) (j m d endAt : Nat)
    (s t : X86.Cpu) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l j m d t
  pc : t.rip = base + BitVec.ofNat 64 endAt

structure Across (start : X86.Cpu) (auth : Authority) (l : Layout) (j m d endAt : Nat)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends Motion start auth l s es t where
  same : memory t = memory s
  cursor : Cursor start auth l endAt j m d t

variable {j m d endAt : Nat} {r : Route}

theorem Cursor.route (h : Cursor start auth l r.offset i n k s)
    (v : Routed l start.rip j m d endAt s (execute r.ops s)) :
    Across start auth l j m d endAt s (r.trace s) (execute r.ops s) := by
  have run := r.path h.active h.pc v.fixed
  have imp : Impact l (stack start) (memory s) (memory (execute r.ops s)) := by
    rw [v.same]
    exact .refl _ _ _
  have motion : Motion start auth l s (r.trace s) (execute r.ops s) :=
    ⟨run,h.active.advance run v.fixed imp.keeps,v.fixed,imp⟩
  exact ⟨motion,v.same,h.advance motion v.pc v.ptrs⟩

theorem Cursor.pair_route (h : Related start other) (a : Cursor start auth l r.offset i n k s)
    (b : Cursor other rights l r.offset i n k t)
    (p : Routed l start.rip j m d endAt s (execute r.ops s))
    (q : Routed l other.rip j m d endAt t (execute r.ops t)) :
    ∃ u z es, es.length ≤ 3 ∧ Across start auth l j m d endAt s es u ∧
      Across other rights l j m d endAt t es z := by
  have eq := Cursor.common h a b
  have dest := p.pc.trans ((congrArg (fun base => base + BitVec.ofNat 64 endAt) h.pc).trans q.pc.symm)
  have same := r.public eq.1 a.active.live b.active.live p.fixed q.fixed dest
  have right := Cursor.route (r := r) b q
  rw [← same] at right
  exact ⟨_,_,_,r.limit s,Cursor.route (r := r) a p,right⟩

#print axioms Route.public
#print axioms Cursor.route
#print axioms Cursor.pair_route

end Crypto.BlsPairingCheck.X86_64
