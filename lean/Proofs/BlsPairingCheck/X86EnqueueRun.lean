import Proofs.BlsPairingCheck.X86Resume
import Proofs.BlsPairingCheck.X86Pack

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


open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
variable {xs rest : List Pair} {ys : List BlsMillerLoop.Pair} {p : Pair} {answer : Bool} {f : Fp12}

def addBound := affineBound + 3

theorem Cursor.queue (h : Related start other)
    (a : Cursor start auth l 722 i (n+1) ys.length s) (b : Cursor other rights l 722 i (n+1) ys.length t)
    (data : AffineData start auth l) (info : AffineData other rights l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (ls : Scan l answer (p :: rest) (memory s) f ys) (rs : Scan l answer (p :: rest) (memory t) f ys)
    (hi : i < l.count) (hk : ys.length < 4) (get : xs[i]? = some p) (finite : p.skip = false) :
    ∃ u z es, es.length ≤ addBound ∧
      Motion start auth l s es u ∧ Motion other rights l t es z ∧
      Batch start auth l i n answer rest f (ys ++ [pack p]) u ∧
      Batch other rights l i n answer rest f (ys ++ [pack p]) z := by
  obtain ⟨r,m,front,lim,x,y⟩ := Before.convert h (a.before (site := .g2)) (b.before (site := .g2))
    data info d e ls rs hi hk get finite
  have c : Cursor start auth l 767 i (n+1) ys.length r := a.advance x.toMotion x.pc x.ptrs
  have v : Cursor other rights l 767 i (n+1) ys.length m := b.advance y.toMotion y.pc y.ptrs
  obtain ⟨u,z,back,cap,one,two⟩ := Cursor.enqueue_pair h c v
  refine ⟨u,z,front ++ back,by rw [List.length_append]; exact Nat.add_le_add lim cap,
    x.toMotion.append one.toMotion,y.toMotion.append two.toMotion,⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rw [List.length_append,List.length_singleton]
    exact one.cursor
  · rw [one.same]
    exact x.scan
  · rw [List.length_append,List.length_singleton]
    exact two.cursor
  · rw [two.same]
    exact y.scan

#print axioms Cursor.queue

end Crypto.BlsPairingCheck.X86_64
