import Proofs.BlsFinalExponentiation.RISCVSave

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 18000

namespace Crypto.BlsFinalExponentiation.RISCV64

open Crypto.RISCV64 (CPU Addr Reg)
open Crypto.AES128CTR.RISCV64 (Op observations runDecoded)
open Crypto.Poly1305.RISCV64 (scalar savedBase)
open Crypto.P256.ModAdd.RISCV64 (sized_phase_grants sized_phase_public)
open Crypto.BlsFp2Add.RISCV64 (no_windows)

def probed (s : CPU) := runDecoded probe s

structure Compared (s t : CPU) : Prop where
  pc : t.pc = s.pc + 10#64
  stack : t.reg 2#5 = s.reg 2#5
  src : t.reg 10#5 = s.reg 10#5
  work : t.reg 11#5 = s.reg 11#5
  dst : t.reg 12#5 = s.reg 12#5
  platform : Platform s t
  size : t.reg 5#5 = s.mem.read64 (s.reg 11#5)
  limit : t.reg 6#5 = 2888#64
  mem : t.mem = s.mem

theorem compare_effect (s : CPU) : Compared s (probed s) := by
  constructor
  all_goals first | (change Platform _ _; rintro r (rfl|rfl)) | skip
  all_goals simp (config := {decide := true}) [probed,probe,capacity,runDecoded,scalar,Op.step,
    Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,
    CPU.reg,CPU.put,CPU.advance,BitVec.add_assoc] <;> rfl

variable {base : Addr}

def checkedState (s : CPU) := runDecoded testSize (probed (saved s))
def decision (n : Nat) : Addr := if needed ≤ n then 46#64 else 42#64

theorem branch_effect (c : Invocation base) :
    (checkedState c.cpu).pc = c.start.pc + decision c.size ∧
    (checkedState c.cpu).regs = (probed (saved c.cpu)).regs ∧
    (checkedState c.cpu).mem = (probed (saved c.cpu)).mem := by
  let t := probed (saved c.cpu)
  have e := compare_effect (saved c.cpu)
  have test : Crypto.RISCV64.Branch.geu.taken (t.reg 5#5) (t.reg 6#5) = decide (needed ≤ c.size) := by
    have lt : c.size < 2^64 := c.entry.valid.representable
    unfold t
    rw [e.size,e.limit,c.headerValue]
    apply Bool.eq_iff_iff.mpr
    simp only [Crypto.RISCV64.Branch.taken, BitVec.ult, BitVec.toNat_ofNat, Nat.mod_eq_of_lt lt, decide_eq_true_eq]
    simp [needed]
  have pc : t.pc = c.start.pc + 38#64 := by
    unfold t
    rw [e.pc,saved_pc,c.entry.pc,BitVec.add_assoc]; rfl
  change (runDecoded testSize t).pc = _ ∧ (runDecoded testSize t).regs = _ ∧ (runDecoded testSize t).mem = _
  by_cases fit : needed ≤ c.size <;>
    simp (config := {decide := true}) [testSize,capacity,runDecoded,scalar,Op.step,
      Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
      Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,test,fit,pc,
      CPU.advance,BitVec.add_assoc,decision,t]

def guardTrace (s : CPU) := entryTrace s ++ trace probe (saved s) ++ trace testSize (probed (saved s))

structure Guard (c : Invocation base) (s : CPU) : Prop where
  path : Path c.start c.ambient c.cpu (guardTrace c.cpu) s
  pc : s.pc = c.start.pc + decision c.size
  stack : s.reg 2#5 = savedBase c.cpu
  src : s.reg 10#5 = c.cpu.reg 10#5
  work : s.reg 11#5 = c.cpu.reg 11#5
  dst : s.reg 12#5 = c.cpu.reg 12#5
  platform : Platform c.cpu s
  mem : s.mem = (saved c.cpu).mem

theorem guard_run (c : Invocation base) : Guard c (checkedState c.cpu) := by
  have e := compare_effect (saved c.cpu)
  obtain ⟨pc,regs,mem⟩ := branch_effect c
  have load := c.savedPlaced.part (a := c.ambient) wrapper_checks.2.2.1
    (by rw [saved_pc,c.entry.pc])
    (sized_phase_grants c.headerWindow wrapper_windows.2.2.1)
  have m : Placed c.start (probed (saved c.cpu)).mem := by rw [e.mem]; exact c.savedPlaced
  have branch := m.part (a := c.ambient) wrapper_checks.2.2.2.1
    (by rw [e.pc,saved_pc,c.entry.pc,BitVec.add_assoc]; rfl)
    (no_windows wrapper_windows.2.2.2.1)
  have reg (r : Reg) : (checkedState c.cpu).reg r = (probed (saved c.cpu)).reg r := by
    simp only [CPU.reg,regs]
  refine ⟨(c.enter.append load).append branch,pc,(reg _).trans (e.stack.trans (saved_sp _)),
    (reg _).trans (e.src.trans (saved_reg _ _ (by decide))),
    (reg _).trans (e.work.trans (saved_reg _ _ (by decide))),
    (reg _).trans (e.dst.trans (saved_reg _ _ (by decide))),?_,mem.trans e.mem⟩
  rintro r (rfl|rfl) <;> exact (reg _).trans ((e.platform _ (by decide)).trans (saved_reg _ _ (by decide)))

theorem guard_public {s t : CPU} (pc : s.pc = t.pc) (sp : s.reg 2#5 = t.reg 2#5)
    (work : s.reg 11#5 = t.reg 11#5) : guardTrace s = guardTrace t := by
  have x : (saved s).pc = (saved t).pc := by rw [saved_pc,saved_pc,pc]
  have p := sized_phase_public wrapper_windows.2.2.1 public_checks.2.2.1 x (by
    intro r h
    change r ∈ ([11] : List Reg) at h
    have only : r = 11#5 := by simpa using h
    subst r
    rw [saved_reg _ _ (by decide),saved_reg _ _ (by decide),work])
  have q := sized_phase_public (s := probed (saved s)) (t := probed (saved t))
    wrapper_windows.2.2.2.1 public_checks.2.2.2.1
    (by rw [(compare_effect _).pc,(compare_effect _).pc,x]) (by intro r h; cases h)
  simp only [guardTrace,trace,entry_public pc sp,p,q]

end Crypto.BlsFinalExponentiation.RISCV64
