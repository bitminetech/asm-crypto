import Proofs.BlsPairingCheck.X86Load
import Proofs.BlsPairingCheck.Canonical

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
variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : X86.Cpu} {rights : Authority}

variable {xs rest : List Pair} {p : Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool} {f : Fp12}

def affineBound := (7 + BlsG2Affine.X86_64.instructionBound) +
  (7 + BlsG1Affine.X86_64.instructionBound)

structure Converted (start : X86.Cpu) (auth : Authority) (l : Layout) (i n : Nat) (answer : Bool)
    (rest : List Pair) (f : Fp12) (ys : List BlsMillerLoop.Pair) (p : Pair)
    (s : X86.Cpu) (es : Trace) (t : X86.Cpu) : Prop extends Motion start auth l s es t where
  pc : t.rip = Site.g1.linkValue start.rip
  ptrs : Pointers l i n ys.length t
  scan : Scan l answer rest (memory t) f (ys ++ [pack p])

theorem LoadedG2.convert {fs : Trace}
    (h : LoadedG2 start auth l i n ys.length p s es t)
    (g : LoadedG1 start auth l i n ys.length p t fs u)
    (scan : Scan l answer (p :: rest) (memory s) f ys) (hk : ys.length < 4) (finite : p.skip = false) :
    Converted start auth l i n answer rest f ys p s (es ++ fs) u :=
  ⟨h.toAfter.toMotion.append g.toAfter.toMotion,g.pc,g.ptrs,
    scan.pack_next h.active.access.frame finite hk (h.written.trans g.written) g.point g.q⟩

theorem Before.convert (h : Related start other)
    (one : Before start auth l i n ys.length .g2 s) (two : Before other rights l i n ys.length .g2 t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (ls : Scan l answer (p :: rest) (memory s) f ys) (rs : Scan l answer (p :: rest) (memory t) f ys)
    (hi : i < l.count) (hk : ys.length < 4) (get : xs[i]? = some p) (finite : p.skip = false) :
    ∃ u z es, es.length ≤ affineBound ∧
      Converted start auth l i n answer rest f ys p s es u ∧
      Converted other rights l i n answer rest f ys p t es z := by
  obtain ⟨a,b,front,first,left,right⟩ := Before.load_g2 h one two data info d e hi hk get
  obtain ⟨u,z,back,last,x,y⟩ := Before.load_g1 h
    (left.toAfter.next_g1 one.travel) (right.toAfter.next_g1 two.travel)
    data info d e (left.row rfl) (right.row rfl) left.q right.q hi hk get
  exact ⟨u,z,front ++ back,by rw [List.length_append];exact Nat.add_le_add first last,
    left.convert x ls hk finite,right.convert y rs hk finite⟩

#print axioms LoadedG2.convert
#print axioms Before.convert

end Crypto.BlsPairingCheck.X86_64
