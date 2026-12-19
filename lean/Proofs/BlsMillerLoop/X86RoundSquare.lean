import Proofs.BlsMillerLoop.X86SquareComplete

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsMillerLoop.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.BlsMillerLoop.Image
open X86
open Crypto.BlsFp12Conjugate.X86_64 (src dst)
open Crypto.ChaCha20.X86_64 (fromReg execute)
open Crypto.BlsFp12CyclotomicPow.X86_64 (clear)
open Crypto.BlsFp12CyclotomicPow.X86_64 (copyOneWord zeroWord observations Grants)
open Crypto.Baseline (Authority)
open Crypto.BlsFp12Conjugate (copyWords copiedRegion)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canWrite)
open Crypto.BlsMiller (Allows)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double.X86_64 (FeatureProfile)

open Crypto.Keccak256 (byteLength)
open Crypto.BlsFp12CyclotomicPow.X86_64 (observed)
open Crypto.X86_64 (Event)
open Crypto.ARM64.Imported (read8_of_cell)
variable [FeatureProfile]
open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsFp6Mul.X86_64 (restrict)
variable {start : Cpu} {auth : Authority} {s t : X86.Cpu} {es : List Event} {b : Buffers} {k : Stack}
  {phase : Sweep} {i : Nat} {xs : List Pair}
variable {m n : Arm64.Memory} {site : Site} {v : BlsMillerLoop.State}
  {f : Fp12} {left right : List Row} {r : Row} {add : Bool}

omit [FeatureProfile] in
theorem Gate.frame (g : Gate start.rip i s t) (b : Buffers) (k : Stack) :
    Impact b k (memory s) (memory t) := by
  unfold memory
  rw [g.mem]
  exact Impact.refl _ _ _

omit [FeatureProfile] in
theorem Gate.value (g : Gate start.rip i s t) (h : Holds b (memory s) v) :
    Holds b (memory t) v := by
  unfold memory
  rw [g.mem]
  exact h

theorem round_square {other : Cpu} {auth' : Authority} (a : Active start auth b k s) (d : Active other auth' b k t) (same : start.rip = other.rip)
    (g : Calls start auth b k s) (j : Calls other auth' b k t)
    (h : FieldData start auth b k m s) (l : FieldData other auth' b k n t)
    (pa : Pointers b s) (pd : Pointers b t)
    (pos : s.rip = start.rip + 1038#64) (pos' : t.rip = other.rip + 1038#64)
    (idx : Index i s) (idx' : Index i t) (hi : i ≤ 62)
    (safe : canonical (start.rip + 1079#64) = true)
    (hs : Holds b (memory s) v) (ht : Holds b (memory t) v) :
    ∃ u w, ∃ es : List Event, es.length ≤ 2 + squareCost ∧
      Path start auth s es u ∧ Path other auth' t es w ∧
      Active start auth b k u ∧ Active other auth' b k w ∧
      Carried s u ∧ Carried t w ∧
      Impact b k (memory s) (memory u) ∧ Impact b k (memory t) (memory w) ∧
      u.rip = start.rip + 1079#64 ∧ w.rip = other.rip + 1079#64 ∧
      Holds b (memory u) (if i = 62 then v else square v) ∧
      Holds b (memory w) (if i = 62 then v else square v) := by
  obtain ⟨p,q,x,y,au,aw⟩ := a.gate_pair d pos pos' same idx idx' hi safe
  have fx := x.frame b k
  have fy := y.frame b k
  have leftVal := x.value hs
  have rightVal := y.value ht
  have pc := x.pc
  have pc' := y.pc
  by_cases first : i = 62
  · rw [squareNext,if_pos first] at pc pc'
    rw [if_pos first]
    exact ⟨_,_,_,by rw [gate_length];exact Nat.le_add_right _ _,p,q,au,aw,x.kept,y.kept,
      fx,fy,pc,pc',leftVal,rightVal⟩
  · rw [squareNext,if_neg first] at pc pc'
    rw [if_neg first]
    obtain ⟨u,w,ev,limit,r1,r2,f1,f2,k1,k2,i1,i2,z1,z2,v1,v2⟩ :=
      square_complete au aw same (g.after p) (j.after q)
        (h.after p fx.outside) (l.after q fy.outside)
        (x.kept.pointers pa) (y.kept.pointers pd) pc pc' leftVal rightVal
    refine ⟨u,w,_,?_,p.append r1,q.append r2,f1,f2,x.kept.trans k1,y.kept.trans k2,
      fx.trans i1,fy.trans i2,z1,z2,v1,v2⟩
    rw [List.length_append,gate_length]
    exact Nat.add_le_add_left limit _

#print axioms Gate.frame
#print axioms Gate.value
#print axioms round_square

end Crypto.BlsMillerLoop.X86_64
