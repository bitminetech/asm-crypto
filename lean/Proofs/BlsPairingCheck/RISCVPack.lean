import Proofs.BlsPairingCheck.RISCVLoad
import Proofs.BlsPairingCheck.Canonical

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
variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
variable {other : Crypto.RISCV64.CPU} {rc : BorrowScope}

variable {xs rest : List Pair} {p : Pair} {ys : List BlsMillerLoop.Pair} {answer : Bool} {f : Fp12}

def affineBound := (7 + BlsG2Affine.RISCV64.instructionBound) +
  (7 + BlsG1Affine.RISCV64.instructionBound)

structure Converted (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (i n : Nat) (answer : Bool)
    (rest : List Pair) (f : Fp12) (ys : List BlsMillerLoop.Pair) (p : Pair)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends Motion start sc l s es t where
  pc : t.pc = Site.g1.linkValue start.pc
  ptrs : Pointers l i n ys.length t
  scan : Scan l answer rest (memory t) f (ys ++ [pack p])

theorem LoadedG2.convert {fs : Trace}
    (h : LoadedG2 start sc l i n ys.length p s es t)
    (g : LoadedG1 start sc l i n ys.length p t fs u)
    (scan : Scan l answer (p :: rest) (memory s) f ys) (hk : ys.length < 4) (finite : p.skip = false) :
    Converted start sc l i n answer rest f ys p s (es ++ fs) u :=
  ⟨h.toAfter.toMotion.append g.toAfter.toMotion,g.pc,g.ptrs,
    scan.pack_next h.active.access.frame finite hk (h.written.trans g.written) g.point g.q⟩

theorem Before.convert (h : Related start other)
    (one : Before start sc l i n ys.length .g2 s) (two : Before other rc l i n ys.length .g2 t)
    (data : AffineData start sc l) (info : AffineData other rc l)
    (d : Input l (memory start) xs) (e : Input l (memory other) xs)
    (ls : Scan l answer (p :: rest) (memory s) f ys) (rs : Scan l answer (p :: rest) (memory t) f ys)
    (hi : i < l.count) (hk : ys.length < 4) (get : xs[i]? = some p) (finite : p.skip = false) :
    ∃ u z es, es.length ≤ affineBound ∧
      Converted start sc l i n answer rest f ys p s es u ∧
      Converted other rc l i n answer rest f ys p t es z := by
  obtain ⟨a,b,front,first,left,right⟩ := Before.load_g2 h one two data info d e hi hk get
  obtain ⟨u,z,back,last,x,y⟩ := Before.load_g1 h
    (left.toAfter.next_g1 one.travel) (right.toAfter.next_g1 two.travel)
    data info d e (left.row rfl) (right.row rfl) left.q right.q hi hk get
  exact ⟨u,z,front ++ back,by rw [List.length_append];exact Nat.add_le_add first last,
    left.convert x ls hk finite,right.convert y rs hk finite⟩

#print axioms LoadedG2.convert
#print axioms Before.convert

end Crypto.BlsPairingCheck.RISCV64
