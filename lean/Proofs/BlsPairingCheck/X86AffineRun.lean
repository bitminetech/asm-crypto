import Proofs.BlsPairingCheck.X86Travel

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

variable {xs : List Pair} {p : Pair}

omit [FeatureProfile] in
theorem Travel.focus (v : Travel start l s) (d : Input l (memory start) xs)
    (frame : Frame l (stack start).full) (hi : i < l.count) (get : xs[i]? = some p) :
    readPair (memory s) (l.current i) = p ∧ (readPair (memory s) (l.current i)).Valid := by
  have hi' : i < xs.length := by rw [d.count];exact hi
  have h := (d.keep frame (v.kept.input frame)).contents i hi'
  rw [List.getElem?_eq_getElem hi',Option.some.injEq] at get
  exact ⟨h.1.trans get,h.1.symm ▸ h.2⟩

structure G1Step (start : X86.Cpu) (l : Layout) (k : Nat) (p : Pair) (s t : X86.Cpu) : Prop where
  returned : Returned s t
  effect : Effect (l.g1Dest k) (stack start).full (memory s) (memory t)
  impact : Impact l (stack start) (memory s) (memory t)
  value : G1Result (memory t) (l.row k) p

theorem ChildEntry.g1_step {base : Word} {c : BlsG1Affine.X86_64.Invocation base}
    (h : ChildEntry start auth l i k .g1 c.cpu) (hk : k < 4)
    (eq : readPair (memory c.cpu) (l.current i) = p)
    (out : BlsG1Affine.X86_64.SerialResult c t) : G1Step start l k p c.cpu t := by
  have a : G1Args l i k c.cpu := h.args
  have both := a.effect (st := stack start) h.fits (by change 1208 ≤ 3624;decide)
    h.access.frame hk h.stack out
  exact ⟨returned_g1 out,both.1,both.2,a.result eq out⟩

theorem ChildEntry.paired_g1 (h : Related start other)
    (one : ChildEntry start auth l i k .g1 s) (two : ChildEntry other rights l i k .g1 t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ BlsG1Affine.X86_64.instructionBound ∧
      Path start auth s es u ∧ Path other rights t es z ∧
      G1Step start l k p s u ∧ G1Step other l k p t z := by
  obtain ⟨ls,lv⟩ := v.focus d one.access.frame hi get
  obtain ⟨rs,rv⟩ := w.focus e two.access.frame hi get
  obtain ⟨a,ea,pa⟩ := one.g1_invocation data v hi hk lv
  have aligned := two.g1_invocation info w hi hk rv
  have eq : g1Base start.rip = g1Base other.rip := congrArg g1Base h.pc
  rw [← eq] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,q⟩ :=
    Entered.g1_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.g1_step hk ls r,two.g1_step hk rs q⟩

structure G2Step (start : X86.Cpu) (l : Layout) (k : Nat) (p : Pair) (s t : X86.Cpu) : Prop where
  returned : Returned s t
  effect : Effect (l.g2Dest k) (stack start).full (memory s) (memory t)
  impact : Impact l (stack start) (memory s) (memory t)
  value : G2Result (memory t) (l.row k) p

theorem ChildEntry.g2_step {base : Word} {c : BlsG2Affine.X86_64.Invocation base}
    (h : ChildEntry start auth l i k .g2 c.cpu) (hk : k < 4)
    (eq : readPair (memory c.cpu) (l.current i) = p)
    (out : BlsG2Affine.X86_64.SerialResult c t) : G2Step start l k p c.cpu t := by
  have a : G2Args l i k c.cpu := h.args.1
  have both := a.effect (st := stack start) h.fits (by change 1512 ≤ 3624;decide)
    h.access.frame hk h.stack out
  exact ⟨returned_g2 out,both.1,both.2,a.result eq out⟩

theorem ChildEntry.paired_g2 (h : Related start other)
    (one : ChildEntry start auth l i k .g2 s) (two : ChildEntry other rights l i k .g2 t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (v : Travel start l s) (w : Travel other l t)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ BlsG2Affine.X86_64.instructionBound ∧
      Path start auth s es u ∧ Path other rights t es z ∧
      G2Step start l k p s u ∧ G2Step other l k p t z := by
  obtain ⟨ls,lv⟩ := v.focus d one.access.frame hi get
  obtain ⟨rs,rv⟩ := w.focus e two.access.frame hi get
  obtain ⟨a,ea,pa⟩ := one.g2_invocation data v hi hk lv
  have aligned := two.g2_invocation info w hi hk rv
  have eq : g2Base start.rip = g2Base other.rip := congrArg g2Base h.pc
  rw [← eq] at aligned
  obtain ⟨b,eb,pb⟩ := aligned
  subst s t
  obtain ⟨u,z,es,length,left,right,r,q⟩ :=
    Entered.g2_pair h a b pa pb one.toEntered two.toEntered
  exact ⟨u,z,es,length,left,right,one.g2_step hk ls r,two.g2_step hk rs q⟩

#print axioms Travel.focus
#print axioms ChildEntry.g1_step
#print axioms ChildEntry.paired_g1
#print axioms ChildEntry.g2_step
#print axioms ChildEntry.paired_g2

end Crypto.BlsPairingCheck.X86_64
