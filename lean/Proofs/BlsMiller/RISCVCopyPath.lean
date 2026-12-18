import Proofs.BlsMiller.RISCVLoop
import Proofs.BlsMiller.RISCVCopy

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4200000
namespace Crypto.BlsMiller.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents aesOps)
open Crypto.AES128CTR.RISCV64 (DataGrants observations observations_append data_grants_append
  runDecoded linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants sized_phase_public sizedPhaseChecked publicPath)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

/-- The load and store use the cursors on entry. The increments and the branch
    perform no data accesses and the branch is the final instruction. -/
structure Moving (c : Cycle) : Prop where
  effect : c.correct
  head : sizedPhaseChecked 8 [c.src] [c.dst] (aesOps c.ops |>.take 2) = true
  straight : (aesOps c.ops |>.take 2).all Crypto.AES128CTR.RISCV64.Op.linear = true
  publicHead : publicPath (aesOps c.ops |>.take 2) = true
  tail : sizedPhaseChecked 0 [] [] (aesOps c.ops |>.drop 2) = true
  publicTail : publicPath (aesOps c.ops |>.drop 2) = true

structure CopyInput (c : Cycle) (s : CPU) (n : Nat) : Prop where
  pos : 0 < n
  small : n < 2^64
  count : s.reg c.count = BitVec.ofNat 64 n
  source : (copiedRegion (s.reg c.src) n).Valid
  target : (copiedRegion (s.reg c.dst) n).Valid
  sep : (copiedRegion (s.reg c.dst) n).Disjoint (copiedRegion (s.reg c.src) n)
  reads : ReadWindow (copiedRegion (s.reg c.src) n) s.mem
  writes : WriteWindow (copiedRegion (s.reg c.dst) n) s.mem

variable {c : Cycle} {s t : CPU} {n : Nat}

theorem Moving.grants (h : Moving c)
    (read : (Access.read (s.reg c.src) .double).permitted s.mem = true)
    (write : (Access.write (s.reg c.dst) .double).permitted s.mem = true) :
    DataGrants (aesOps c.ops) s := by
  rw [← List.take_append_drop 2 (aesOps c.ops),data_grants_append]
  refine ⟨sized_phase_grants ⟨?_,?_⟩ h.head,sized_phase_grants ⟨by simp,by simp⟩ h.tail⟩
  · intro r mem off _ fit
    rw [List.mem_singleton.mp mem,show off = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact read
  · intro r mem off _ fit
    rw [List.mem_singleton.mp mem,show off = 0 by omega,show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero]
    exact write

theorem Moving.trace (h : Moving c) (pc : s.pc = t.pc) (src : s.reg c.src = t.reg c.src)
    (dst : s.reg c.dst = t.reg c.dst) : observations (aesOps c.ops) s = observations (aesOps c.ops) t := by
  let front := (aesOps c.ops).take 2
  have eq : observations front s = observations front t := by
    apply sized_phase_public h.head h.publicHead pc
    intro r seen
    change r ∈ [c.src,c.dst] at seen
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    · exact src
    · exact dst
  have cursor : (runDecoded front s).pc = (runDecoded front t).pc := by
    unfold front
    rw [linear_run_pc _ _ h.straight,linear_run_pc _ _ h.straight,pc]
  rw [← List.take_append_drop 2 (aesOps c.ops),observations_append,observations_append]
  exact congrArg₂ List.append eq (sized_phase_public h.tail h.publicTail cursor
    (show ∀ r ∈ ([] : List Reg), (runDecoded front s).reg r = (runDecoded front t).reg r by simp))

theorem CopyInput.at_step (a : CopyInput c s n) (h : Moving c) (i : Nat) (fit : i ≤ n) :
    Progress c s (loop c.ops i s) n i :=
  Cycle.progress h.effect s n a.pos a.small a.count a.source a.target a.sep i fit

theorem Moving.path {start : CPU} {k : Bool} {off : Nat} (h : Moving c) (a : CopyInput c s n)
    (placed : Placed k start s) (pc : s.pc = start.pc + BitVec.ofNat 64 off)
    (checked : checkFragment (wrapper k) off (aesOps c.ops) = true) (i : Nat) (fit : i ≤ n) :
    Path k start s (loopEvents c.ops s i) (loop c.ops i s) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    have before := ih (by omega)
    have cursor := a.at_step h i (by omega)
    have here := cursor.pc
    rw [if_neg (by omega : i ≠ n),pc] at here
    apply before.append
    apply fragment_path (before.keeps_placed placed) here checked
    apply h.grants
    · rw [cursor.source]
      exact before.permission _ (a.reads (8 * i) (by omega)
        (by change 8 * i+8 ≤ 8*n; omega))
    · rw [cursor.target]
      exact before.permission _ (a.writes (8 * i) (by omega)
        (by change 8 * i+8 ≤ 8*n; omega))

theorem Moving.public_trace (h : Moving c) (a : CopyInput c s n) (b : CopyInput c t n)
    (pc : s.pc = t.pc) (src : s.reg c.src = t.reg c.src) (dst : s.reg c.dst = t.reg c.dst)
    (i : Nat) (fit : i ≤ n) : loopEvents c.ops s i = loopEvents c.ops t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have x := a.at_step h i (by omega)
    have y := b.at_step h i (by omega)
    exact congrArg₂ List.append (ih (by omega)) (h.trace (by rw [x.pc,y.pc,pc])
      (by rw [x.source,y.source,src]) (by rw [x.target,y.target,dst]))

#print axioms Moving.grants
#print axioms Moving.trace
#print axioms CopyInput.at_step
#print axioms Moving.path
#print axioms Moving.public_trace

end Crypto.BlsMiller.RISCV64
