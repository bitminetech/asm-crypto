import Proofs.BlsPairingCheck.RISCVResume
import Proofs.BlsPairingCheck.RISCVPack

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


open EthLib.Cryptography.Bls (Fp12)
open Crypto.BlsMillerLoop (Acc record)
variable {xs rest : List Pair} {ys : List BlsMillerLoop.Pair} {p : Pair} {answer : Bool} {f : Fp12}

def addBound := affineBound + 3

theorem Cursor.queue (h : Related start other)
    (a : Cursor start sc l 160 i (n+1) ys.length s) (b : Cursor other rc l 160 i (n+1) ys.length t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (ls : Scan l answer (p :: rest) (memory s) f ys) (rs : Scan l answer (p :: rest) (memory t) f ys)
    (hi : i < l.count) (hk : ys.length < 4) (get : xs[i]? = some p) (finite : p.skip = false) :
    ∃ u z es, es.length ≤ addBound ∧
      Motion start sc l s es u ∧ Motion other rc l t es z ∧
      Batch start sc l i n answer rest f (ys ++ [pack p]) u ∧
      Batch other rc l i n answer rest f (ys ++ [pack p]) z := by
  obtain ⟨r,m,front,lim,x,y⟩ := Before.convert h (a.before (site := .g2)) (b.before (site := .g2))
    data info d e ls rs hi hk get finite
  have c : Cursor start sc l 194 i (n+1) ys.length r := a.advance x.toMotion x.pc x.ptrs
  have v : Cursor other rc l 194 i (n+1) ys.length m := b.advance y.toMotion y.pc y.ptrs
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

end Crypto.BlsPairingCheck.RISCV64
