import Proofs.BlsPairingCheck.RISCVRoute

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

set_option maxHeartbeats 350000
set_option backward.isDefEq.respectTransparency true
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

theorem Route.public (r : Route) (pc : s.pc = t.pc)

    (_a : Preserved s (runDecoded r.ops s)) (_b : Preserved t (runDecoded r.ops t))
    (_dest : (runDecoded r.ops s).pc = (runDecoded r.ops t).pc) :
    r.trace s = r.trace t := by

  have add (w : CPU) (d j : Crypto.RISCV64.Reg) (v : Word) (k : Nat) :
      (scalar (.addi d j v) k).accesses w = [.fetch w.pc k] := rfl
  have br (w : CPU) (op : Crypto.RISCV64.Branch) (a b : Crypto.RISCV64.Reg) (v : Word) :
      (scalar (.branch op a b v) 4).accesses w = [.fetch w.pc 4] := rfl
  have jump (w : CPU) : (scalar (.jump 196) 2).accesses w = [.fetch w.pc 2] := rfl
  cases r <;> simp only [trace,ops,advance,bump,full,reset,List.cons_append,List.nil_append,
    observations,scalar_step,Instruction.step,add,br,jump,CPU.advance,CPU.put,pc]

structure Routed (l : Layout) (base : Word) (j m d endAt : Nat)
    (s t : Crypto.RISCV64.CPU) : Prop where
  fixed : Preserved s t
  same : memory t = memory s
  ptrs : Pointers l j m d t
  pc : t.pc = base + BitVec.ofNat 64 endAt

structure Across (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) (j m d endAt : Nat)
    (s : Crypto.RISCV64.CPU) (es : Trace) (t : Crypto.RISCV64.CPU) : Prop extends Motion start sc l s es t where
  same : memory t = memory s
  cursor : Cursor start sc l endAt j m d t

variable {j m d endAt : Nat} {r : Route}

theorem Cursor.route (h : Cursor start sc l r.offset i n k s)
    (v : Routed l start.pc j m d endAt s (runDecoded r.ops s)) :
    Across start sc l j m d endAt s (r.trace s) (runDecoded r.ops s) := by
  have run := r.path h.active h.pc v.fixed
  have imp : Impact l (stack start) (memory s) (memory (runDecoded r.ops s)) := by
    rw [v.same]
    exact .refl _ _ _
  have motion : Motion start sc l s (r.trace s) (runDecoded r.ops s) :=
    ⟨run,h.active.advance run v.fixed imp.keeps,v.fixed,imp⟩
  exact ⟨motion,v.same,h.advance motion v.pc v.ptrs⟩

theorem Cursor.pair_route (h : Related start other) (a : Cursor start sc l r.offset i n k s)
    (b : Cursor other rc l r.offset i n k t)
    (p : Routed l start.pc j m d endAt s (runDecoded r.ops s))
    (q : Routed l other.pc j m d endAt t (runDecoded r.ops t)) :
    ∃ u z es, es.length ≤ 3 ∧ Across start sc l j m d endAt s es u ∧
      Across other rc l j m d endAt t es z := by
  have eq := Cursor.common h a b
  have dest := p.pc.trans ((congrArg (fun base => base + BitVec.ofNat 64 endAt) h.pc).trans q.pc.symm)
  have same := r.public eq.1  p.fixed q.fixed dest
  have right := Cursor.route (r := r) b q
  rw [← same] at right
  exact ⟨_,_,_,r.limit s,Cursor.route (r := r) a p,right⟩

#print axioms Route.public
#print axioms Cursor.route
#print axioms Cursor.pair_route

end Crypto.BlsPairingCheck.RISCV64
