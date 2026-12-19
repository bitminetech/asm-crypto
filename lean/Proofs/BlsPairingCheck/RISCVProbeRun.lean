import Proofs.BlsPairingCheck.RISCVProbeEnd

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
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.RISCV64 (Width)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

variable {q : Probe} {j : Nat} {a : Word}
open Crypto.ARM64.Imported (caller_region_read)


theorem Cursor.probe {hit : Bool} (h : Related start other) (a : Cursor start sc l (probeAt q) i n k s) (b : Cursor other rc l (probeAt q) i n k t)
    (allowed : q.allowed l i)
    (p : q.result l i (memory s) = hit) (d : q.result l i (memory t) = hit) :
    ∃ u z es, es.length ≤ 335 ∧
      Across start sc l i n k (probeNext q hit) s es u ∧
      Across other rc l i n k (probeNext q hit) t es z ∧
      zeroFlag u = hit ∧ zeroFlag z = hit := by
  obtain ⟨x,src⟩ := a.start_read
  obtain ⟨y,dst⟩ := b.start_read
  have pos := Cursor.common h a b
  have front := setup_public q pos.1
  rw [← front] at y
  obtain ⟨r,m,mid,lim,left,right,w,v⟩ := Cursor.read_pair h x.cursor y.cursor src dst allowed
  have lo : (r.reg 5 == 0#64) = hit := by
    rw [w.value,left.same,x.same]
    exact p
  have hi : (m.reg 5 == 0#64) = hit := by
    rw [v.value,right.same,y.same]
    exact d
  obtain ⟨one,flag⟩ := left.cursor.end_read lo
  obtain ⟨two,both⟩ := right.cursor.end_read hi
  rw [← Cursor.end_public h left.cursor right.cursor lo hi] at two
  refine ⟨_,_,_,?_,x.then_do (left.then_do one),y.then_do (right.then_do two),flag,both⟩
  rw [List.length_append,List.length_append]
  exact Nat.add_le_add (setup_bound q s) (Nat.add_le_add lim (end_limit q r))

def pairNext (skip : Bool) := if skip then 196 else 160

theorem Cursor.probe_pair {p : Pair} (h : Related start other) (a : Cursor start sc l 104 i n k s) (b : Cursor other rc l 104 i n k t)
    (hi : i < l.count) (v : p.Valid) (d : readPair (memory s) (l.current i) = p)
    (e : readPair (memory t) (l.current i) = p) :
    Reaches start sc other rc l s t i n k (pairNext p.skip) 670 := by
  have x : Probe.left.result l i (memory s) = p.decode.1.isInfinity := by
    rw [left_result,left_flag (d.symm ▸ v),d]
  have y : Probe.left.result l i (memory t) = p.decode.1.isInfinity := by
    rw [left_result,left_flag (e.symm ▸ v),e]
  obtain ⟨u,z,front,lim,one,two,_,_⟩ := Cursor.probe (q := .left) h a b (fun _ => hi) x y
  change Reaches start sc other rc l s t i n k (pairNext (p.decode.1.isInfinity || p.decode.2.isInfinity)) 670
  cases empty : p.decode.1.isInfinity with
  | true =>
    rw [empty] at one two
    exact ⟨u,z,front,lim.trans (by decide),one,two⟩
  | false =>
    rw [empty] at one two
    have lft : Probe.right.result l i (memory u) = p.decode.2.isInfinity := by
      rw [one.same,right_result,right_flag (d.symm ▸ v),d]
    have rgt : Probe.right.result l i (memory z) = p.decode.2.isInfinity := by
      rw [two.same,right_result,right_flag (e.symm ▸ v),e]
    obtain ⟨r,m,back,cap,g,b',_,_⟩ := Cursor.probe (q := .right) h one.cursor two.cursor (fun _ => hi) lft rgt
    exact ⟨r,m,front ++ back,by rw [List.length_append]; exact Nat.add_le_add lim cap,
      one.then_do g,two.then_do b'⟩

#print axioms Cursor.probe
#print axioms Cursor.probe_pair

end Crypto.BlsPairingCheck.RISCV64
