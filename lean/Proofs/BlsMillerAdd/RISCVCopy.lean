import Proofs.BlsMillerAdd.RISCVCopyStep
import Proofs.BlsMillerAdd.RISCVOne
import Proofs.BlsG2Add.RISCVFillNative

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 4800000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.BlsMillerAdd.Image
open Crypto.BlsMiller (Layout)
open Crypto.BlsMiller.RISCV64 (Cycle)
open Crypto.RISCV64 (CPU Addr Reg reg_put reg_advance pc_put pc_advance)
open Crypto.Poly1305.RISCV64 (Op execute scalar)
open Crypto.BlsG2Double.RISCV64 (loop)
open Crypto.BlsG2Add.RISCV64 (aesOps loop_keeps_reg execute_keeps_reg)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords)

def afterQ (s : CPU) := loop copyCycle 24 (execute copyQ s)
def afterOne (s : CPU) := loop oneCycle 6 (execute oneSetup s)
def afterT (s : CPU) := loop copyCycle 36 (execute copyT s)

theorem transfer_done {s : CPU} {n : Nat} {src dst : Addr}
    (source : s.reg 11#5 = src) (target : s.reg 10#5 = dst)
    (pos : 0 < n) (small : n < 2^64) (count : s.reg 12#5 = BitVec.ofNat 64 n)
    (regions : (copiedRegion src n).Valid ∧ (copiedRegion dst n).Valid ∧
      (copiedRegion dst n).Disjoint (copiedRegion src n)) :
    let t := loop copyCycle n s
    t.mem = copyWords s.mem dst src n ∧ t.reg 10#5 = dst + BitVec.ofNat 64 (8*n) ∧
    t.pc = s.pc + 12#64 := by
  change s.reg transfer.src = src at source
  change s.reg transfer.dst = dst at target
  have h := Cycle.progress transfer_correct s n pos small count
    (by rw [source]; exact regions.1) (by rw [target]; exact regions.2.1)
    (by rw [source,target]; exact regions.2.2) n (Nat.le_refl _)
  have m := h.memory
  rw [source,target] at m
  exact ⟨m, h.target.trans (by rw [target]), h.pc.trans (if_pos rfl)⟩

variable {l : Layout} {s : CPU} {base : Addr}

theorem q_setup (p : Pointers l s) :
    let t := execute copyQ s
    t.reg 11#5 = l.q ∧ t.reg 10#5 = l.work ∧ t.reg 12#5 = 24#64 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 6#64 := by
  simp [copyQ,ptr,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc, show s.reg 0#5 = 0#64 from Crypto.RISCV64.reg_zero s]
  exact ⟨p.affine,p.work⟩

theorem t_setup (p : Pointers l s) (dst : s.reg 10#5 = l.work + 240#64) :
    let t := execute copyT s
    t.reg 11#5 = l.t ∧ t.reg 10#5 = l.work + 288#64 ∧ t.reg 12#5 = 36#64 ∧
    t.mem = s.mem ∧ t.pc = s.pc + 10#64 := by
  simp [copyT,ptr,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,dst]
  exact p.point

def constant (base : Addr) := base + BitVec.ofInt 64 riscvOneDelta

theorem one_setup (pc : s.pc = base + 234#64) :
    let t := execute oneSetup s
    t.reg 11#5 = constant base ∧ t.reg 10#5 = s.reg 10#5 ∧ t.reg 12#5 = 6#64 ∧
    t.mem = s.mem ∧ t.pc = base + 248#64 := by
  simp [oneSetup,constant,scalar,execute,Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,pc,
    reg_put,reg_advance,pc_put,pc_advance,BitVec.add_assoc,riscvOneDelta]

theorem q_effect (v : l.Valid) (add : l.addition = true) (p : Pointers l s)
    (pc : s.pc = base + 216#64) :
    (afterQ s).mem = copyWords s.mem l.work l.q 24 ∧
    (afterQ s).reg 10#5 = l.work + 192#64 ∧ (afterQ s).pc = base + 234#64 := by
  obtain ⟨a,b,n,m,k⟩ := q_setup p
  obtain ⟨out,ptr,atEnd⟩ := transfer_done a b (n := 24) (by decide) (by decide) n (q_regions v add)
  rw [m] at out
  rw [k,pc,BitVec.add_assoc,BitVec.add_assoc] at atEnd
  exact ⟨out,ptr,atEnd⟩

theorem one_effect (pc : s.pc = base + 234#64) (dst : s.reg 10#5 = l.work + 192#64)
    (pool : Pool s.mem (l.work + 192#64) (constant base)) :
    SetOne (l.work + 192#64) s.mem (afterOne s).mem ∧
    (afterOne s).reg 10#5 = l.work + 240#64 ∧ (afterOne s).pc = base + 264#64 := by
  obtain ⟨a,b,n,m,k⟩ := one_setup pc
  have h := fill_progress (execute oneSetup s) (by rw [m,a,b,dst]; exact pool) n 6 (by decide)
  have out := h.memory
  rw [m,a,b,dst] at out
  refine ⟨?_, h.target.trans ?_, h.pc.trans ?_⟩
  · rw [afterOne,out]
    exact pool.complete
  · rw [b,dst,BitVec.add_assoc]
    rfl
  · rw [if_pos rfl,k,BitVec.add_assoc]
    rfl

theorem t_effect (v : l.Valid) (p : Pointers l s) (pc : s.pc = base + 264#64)
    (dst : s.reg 10#5 = l.work + 240#64) :
    (afterT s).mem = copyWords s.mem (l.work + 288#64) l.t 36 ∧
    (afterT s).pc = base + 286#64 := by
  obtain ⟨a,b,n,m,k⟩ := t_setup p dst
  obtain ⟨out,_,atEnd⟩ := transfer_done a b (n := 36) (by decide) (by decide) n (t_regions v)
  rw [m] at out
  rw [k,pc,BitVec.add_assoc,BitVec.add_assoc] at atEnd
  exact ⟨out,atEnd⟩

#print axioms transfer_done
#print axioms q_setup
#print axioms t_setup
#print axioms one_setup
#print axioms q_effect
#print axioms one_effect
#print axioms t_effect

end Crypto.BlsMillerAdd.RISCV64
