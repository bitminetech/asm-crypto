import Proofs.BlsMillerAdd.RISCVMoves

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 1150000
namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.Poly1305.RISCV64 (Op execute)
open Crypto.AES128CTR.RISCV64 (DataGrants FixedOperands DataOperand observations
  observations_append run_core linear_run_pc)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_public)
open Crypto.BlsG2Double.RISCV64 (aesOps loopEvents loop)
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Path Context fragment_path)

theorem copy_grants (s : CPU)
    (read : (Access.read (s.reg 11#5) .double).permitted s.mem = true)
    (write : (Access.write (s.reg 10#5) .double).permitted s.mem = true)
    (other : (Access.write (s.reg 10#5+48#64) .double).permitted s.mem = true) :
    DataGrants (aesOps oneCycle) s := by
  let head := oneCycle.take 3
  let tail := oneCycle.drop 3
  have loads : DataGrants (aesOps head) s := by
    apply DataGrants.of_fixed_operands _ _ [11#5,10#5] (FixedOperands.of_check (by decide +kernel))
    intro op found a operand
    have listed := List.mem_filterMap.mpr ⟨op,found,operand⟩
    change a ∈ [⟨false,11#5,0#64,.double⟩,⟨true,10#5,0#64,.double⟩,⟨true,10#5,48#64,.double⟩] at listed
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at listed
    rcases listed with rfl | rfl | rfl
    · simpa [DataOperand.access] using read
    · simpa [DataOperand.access] using write
    · simpa [DataOperand.access] using other
  rw [show oneCycle = head ++ tail from rfl,aesOps,List.map_append]
  exact (Crypto.AES128CTR.RISCV64.data_grants_append _ _ _).mpr ⟨loads,DataGrants.no_memory _ _ rfl⟩

private theorem linear_end (ops : List Op) {s t : CPU} (linear : (aesOps ops).all Crypto.AES128CTR.RISCV64.Op.linear = true)
    (pc : s.pc = t.pc) : (execute ops s).pc = (execute ops t).pc := by
  rw [← run_core ops s,← run_core ops t]
  change (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) s).pc =
    (Crypto.AES128CTR.RISCV64.runDecoded (aesOps ops) t).pc
  rw [linear_run_pc _ _ linear,linear_run_pc _ _ linear,pc]


private theorem cycle_public {s t : CPU} (pc : s.pc = t.pc)
    (src : s.reg 11#5 = t.reg 11#5) (dst : s.reg 10#5 = t.reg 10#5) :
    observations (aesOps oneCycle) s = observations (aesOps oneCycle) t := by
  let first := oneCycle.take 3
  let last := oneCycle.drop 3
  have front : observations (aesOps first) s = observations (aesOps first) t := by
    apply sized_phase_public (extent := 56) (read := [11#5]) (write := [10#5])
      (by decide +kernel) (by decide +kernel) pc
    intro r seen
    change r ∈ [11#5,10#5] at seen
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at seen
    rcases seen with rfl | rfl
    · exact src
    · exact dst
  have tail := free_public (ops := last) (by decide +kernel) (by decide +kernel)
    (linear_end first (by decide +kernel) pc)
  rw [show aesOps oneCycle = aesOps first ++ aesOps last from rfl, observations_append, observations_append]
  exact congrArg₂ List.append front (by rw [show aesOps first = first.map .core from rfl,run_core,run_core]; exact tail)

structure FillInput (s : CPU) : Prop where
  pool : Pool s.mem (s.reg 10#5) (s.reg 11#5)
  count : s.reg 12#5 = 6#64
  reads : ∀ i < 6, (Access.read (s.reg 11#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  writes : ∀ i < 6, (Access.write (s.reg 10#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true
  zero : ∀ i < 6, (Access.write (s.reg 10#5 + BitVec.ofNat 64 (8 * i) + 48#64) .double).permitted s.mem = true

variable {start other s t : CPU} {own : Nat} {l : Layout}

theorem FillInput.path (a : FillInput s) (placed : Crypto.BlsMiller.RISCV64.Placed true start s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 248) (i : Nat) (fit : i ≤ 6) :
    Path true start s (loopEvents oneCycle s i) (loop oneCycle i s) := by
  induction i with
  | zero => exact .nil _
  | succ i ih =>
    have before := ih (by omega)
    have cur := fill_progress s a.pool a.count i (by omega)
    have here := cur.pc
    rw [if_neg (by omega : i ≠ 6),pc] at here
    apply before.append
    apply fragment_path (before.keeps_placed placed) here exact_fragments.2.2.2.1
    apply copy_grants
    · rw [cur.source]
      exact before.permission _ (a.reads i (by omega))
    · rw [cur.target]
      exact before.permission _ (a.writes i (by omega))
    · rw [cur.target]
      exact before.permission _ (a.zero i (by omega))

theorem FillInput.public (a : FillInput s) (b : FillInput t) (pc : s.pc = t.pc)
    (src : s.reg 11#5 = t.reg 11#5) (dst : s.reg 10#5 = t.reg 10#5)
    (i : Nat) (fit : i ≤ 6) : loopEvents oneCycle s i = loopEvents oneCycle t i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have x := fill_progress s a.pool a.count i (by omega)
    have y := fill_progress t b.pool b.count i (by omega)
    exact congrArg₂ List.append (ih (by omega)) (cycle_public (by rw [x.pc,y.pc,pc])
      (by rw [x.source,y.source,src]) (by rw [x.target,y.target,dst]))

structure ZReady (start : CPU) (l : Layout) (own : Nat) (s : CPU) : Prop where
  ctx : Context true start l own s
  pc : s.pc = start.pc + 234#64
  dst : s.reg 10#5 = l.work + 192#64
  pool : Pool s.mem (l.work + 192#64) (constant start.pc)

theorem ZReady.input (a : ZReady start l own s) : FillInput (execute oneSetup s) := by
  obtain ⟨x,y,n,m,_⟩ := one_setup a.pc
  have write := work_right a.ctx
  have enough : 672 ≤ (l.bank .work).bytes := by
    change 672 ≤ if l.addition then 672 else 768
    split <;> decide
  refine ⟨by rw [x,y,m,a.dst]; exact a.pool,n,?_,?_,?_⟩
  · intro i hi
    rw [x,m]
    exact a.ctx.readOne rfl (8 * i) (by omega) (by change 8 * i + 8 ≤ 48; omega)
  · intro i hi
    rw [y,m,a.dst,show 192#64 = BitVec.ofNat 64 192 from rfl,BitVec.add_assoc,← BitVec.ofNat_add]
    exact write (192 + 8 * i) (by omega) (by omega)
  · intro i hi
    rw [y,m,a.dst,show 192#64 = BitVec.ofNat 64 192 from rfl,show 48#64 = BitVec.ofNat 64 48 from rfl,
      BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add]
    exact write (192 + (8 * i + 48)) (by omega) (by omega)

def oneEvents (s : CPU) := observations (aesOps oneSetup) s ++ loopEvents oneCycle (execute oneSetup s) 6

theorem ZReady.path (a : ZReady start l own s) : Path true start s (oneEvents s) (afterOne s) := by
  have first := fragment_path (ops := oneSetup) a.ctx.placed (off := 234) a.pc exact_fragments.2.2.1
    (DataGrants.no_memory _ _ rfl)
  exact first.append (a.input.path (first.keeps_placed a.ctx.placed) (one_setup a.pc).2.2.2.2 6 (by decide))

theorem ZReady.public (a : ZReady start l own s) (b : ZReady other l own t) (pc : start.pc = other.pc) :
    oneEvents s = oneEvents t := by
  obtain ⟨x,y,_,_,p⟩ := one_setup a.pc
  obtain ⟨u,v,_,_,q⟩ := one_setup b.pc
  have here : s.pc = t.pc := by rw [a.pc,b.pc,pc]
  exact congrArg₂ List.append
    (free_public (ops := oneSetup) (by decide +kernel) (by decide +kernel) here)
    (a.input.public b.input (by rw [p,q,pc]) (by rw [x,u,pc]) (by rw [y,v,a.dst,b.dst]) 6 (by decide))

#print axioms copy_grants
#print axioms FillInput.path
#print axioms FillInput.public
#print axioms ZReady.input
#print axioms ZReady.path
#print axioms ZReady.public

end Crypto.BlsMillerAdd.RISCV64
