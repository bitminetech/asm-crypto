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

variable {xs : List Pair} {p : Pair}

structure LoadedG2 (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k : Nat) (p : Pair)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends After start auth l i n k .g2 s es t where
  written : Packed l (stack start).full k (memory s) (memory t)
  q : G2Result (memory t) (l.row k) p

theorem Launched.load_g2 (a : Launched start auth l i n k .g2 s)
    (run : Path start auth (Site.g2.child start.rip s) es t)
    (step : G2Step start l k p (Site.g2.child start.rip s) t) :
    LoadedG2 start auth l i n k p s (Site.g2.trace start.rip s ++ es) t := by
  have d := dispatch_packed a.dispatch a.active.fits l k
  exact ⟨a.after_call run step.returned step.impact,d.trans step.effect.g2_packed,step.value⟩

theorem Before.load_g2 (h : Related start other)
    (one : Before start auth l i n k .g2 s) (two : Before other rights l i n k .g2 t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ 7 + BlsG2Affine.X86_64.instructionBound ∧
      LoadedG2 start auth l i n k p s es u ∧ LoadedG2 other rights l i n k p t es z := by
  have a := one.g2 hk
  have b := two.g2 hk
  obtain ⟨u,z,es,limit,left,right,r1,r2⟩ := ChildEntry.paired_g2 h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel) d e hi hk get
  have v := a.load_g2 left r1
  have w := b.load_g2 right r2
  rw [← Before.events h one two] at w
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.g2.limit start.rip s) limit,v,w⟩

structure LoadedG1 (start : X86.Cpu) (auth : Authority) (l : Layout) (i n k : Nat) (p : Pair)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends After start auth l i n k .g1 s es t where
  written : Packed l (stack start).full k (memory s) (memory t)
  q : G2Result (memory t) (l.row k) p
  point : G1Result (memory t) (l.row k) p

theorem Launched.load_g1 (a : Launched start auth l i n k .g1 s)
    (run : Path start auth (Site.g1.child start.rip s) es t)
    (step : G1Step start l k p (Site.g1.child start.rip s) t)
    (hk : k < 4) (v : G2Result (memory s) (l.row k) p) :
    LoadedG1 start auth l i n k p s (Site.g1.trace start.rip s ++ es) t := by
  have d := dispatch_packed a.dispatch a.active.fits l k
  have f := a.active.access.frame
  have q := v.dispatch a.dispatch a.active.fits f hk
  exact ⟨a.after_call run step.returned step.impact,d.trans (step.effect.g1_packed f hk),
    step.effect.keep_g2 f hk q,step.value⟩

theorem Before.load_g1 (h : Related start other)
    (one : Before start auth l i n k .g1 s) (two : Before other rights l i n k .g1 t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (r : s.regs.get .rbx = l.row k) (q : t.regs.get .rbx = l.row k)
    (first : G2Result (memory s) (l.row k) p) (second : G2Result (memory t) (l.row k) p)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ 7 + BlsG1Affine.X86_64.instructionBound ∧
      LoadedG1 start auth l i n k p s es u ∧ LoadedG1 other rights l i n k p t es z := by
  have a := one.g1 r
  have b := two.g1 q
  obtain ⟨u,z,es,limit,left,right,r1,r2⟩ := ChildEntry.paired_g1 h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel) d e hi hk get
  have v := a.load_g1 left r1 hk first
  have w := b.load_g1 right r2 hk second
  rw [← Before.events h one two] at w
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.g1.limit start.rip s) limit,v,w⟩

#print axioms Launched.load_g2
#print axioms Before.load_g2
#print axioms Launched.load_g1
#print axioms Before.load_g1

end Crypto.BlsPairingCheck.X86_64
