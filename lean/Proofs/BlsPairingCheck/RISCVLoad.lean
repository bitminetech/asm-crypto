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

variable {xs : List Pair} {p : Pair}

structure LoadedG2 (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k : Nat) (p : Pair)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends After start sc l i n k .g2 s es t where
  written : Packed l (stack start).full k (memory s) (memory t)
  q : G2Result (memory t) (l.row k) p

theorem Launched.load_g2 (a : Launched start sc l i n k .g2 s)
    (run : Path start sc (Site.g2.child start.pc s) es t)
    (step : G2Step start l k p (Site.g2.child start.pc s) t) :
    LoadedG2 start sc l i n k p s (Site.g2.trace s ++ es) t := by
  have d := dispatch_packed a.dispatch a.active.fits l k
  exact ⟨a.after_call run step.returned step.impact,d.trans step.effect.g2_packed,step.value⟩

theorem Before.load_g2 (h : Related start other)
    (one : Before start sc l i n k .g2 s) (two : Before other rc l i n k .g2 t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ 7 + BlsG2Affine.RISCV64.instructionBound ∧
      LoadedG2 start sc l i n k p s es u ∧ LoadedG2 other rc l i n k p t es z := by
  have a := one.g2 hk
  have b := two.g2 hk
  obtain ⟨u,z,es,limit,left,right,r1,r2⟩ := ChildEntry.paired_g2 h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel) d e hi hk get
  have v := a.load_g2 left r1
  have w := b.load_g2 right r2
  rw [← Before.events h one two] at w
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.g2.limit s) limit,v,w⟩

structure LoadedG1 (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n k : Nat) (p : Pair)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends After start sc l i n k .g1 s es t where
  written : Packed l (stack start).full k (memory s) (memory t)
  q : G2Result (memory t) (l.row k) p
  point : G1Result (memory t) (l.row k) p

theorem Launched.load_g1 (a : Launched start sc l i n k .g1 s)
    (run : Path start sc (Site.g1.child start.pc s) es t)
    (step : G1Step start l k p (Site.g1.child start.pc s) t)
    (hk : k < 4) (v : G2Result (memory s) (l.row k) p) :
    LoadedG1 start sc l i n k p s (Site.g1.trace s ++ es) t := by
  have d := dispatch_packed a.dispatch a.active.fits l k
  have f := a.active.access.frame
  have q := v.dispatch a.dispatch a.active.fits f hk
  exact ⟨a.after_call run step.returned step.impact,d.trans (step.effect.g1_packed f hk),
    step.effect.keep_g2 f hk q,step.value⟩

theorem Before.load_g1 (h : Related start other)
    (one : Before start sc l i n k .g1 s) (two : Before other rc l i n k .g1 t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (r : s.reg 23 = l.row k) (q : t.reg 23 = l.row k)
    (first : G2Result (memory s) (l.row k) p) (second : G2Result (memory t) (l.row k) p)
    (hi : i < l.count) (hk : k < 4) (get : xs[i]? = some p) :
    ∃ u z es, es.length ≤ 7 + BlsG1Affine.RISCV64.instructionBound ∧
      LoadedG1 start sc l i n k p s es u ∧ LoadedG1 other rc l i n k p t es z := by
  have a := one.g1 r
  have b := two.g1 q
  obtain ⟨u,z,es,limit,left,right,r1,r2⟩ := ChildEntry.paired_g1 h a.ready b.ready data info
    (a.travel one.travel) (b.travel two.travel) d e hi hk get
  have v := a.load_g1 left r1 hk first
  have w := b.load_g1 right r2 hk second
  rw [← Before.events h one two] at w
  exact ⟨u,z,_,by rw [List.length_append];exact Nat.add_le_add (Site.g1.limit s) limit,v,w⟩

#print axioms Launched.load_g2
#print axioms Before.load_g2
#print axioms Launched.load_g1
#print axioms Before.load_g1

end Crypto.BlsPairingCheck.RISCV64
