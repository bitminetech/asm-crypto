import Proofs.BlsPairingCheck.RISCVProbeCode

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

structure Reading (q : Probe) (l : Layout) (i j : Nat) (s : Crypto.RISCV64.CPU) : Prop where
  addr : s.reg 29 = word (q.base l i) j
  value : s.reg 5 = reduceWords (memory s) (q.base l i) j
  count : s.reg 7 = BitVec.ofNat 64 (q.words-j)

def setupEvents (q : Probe) (s : Crypto.RISCV64.CPU) : Trace := nativeEvents (observations (probeStart q) s)

theorem setup_zero (q : Probe) (p : Pointers l i n k s)
    (pc : s.pc = start.pc + BitVec.ofNat 64 (probeAt q)) :
    let t := runDecoded (probeStart q) s
    Preserved s t ∧ t.pc = start.pc + BitVec.ofNat 64 (readAt q) ∧ memory t = memory s ∧
    Pointers l i n k t ∧ Reading q l i 0 t := by
  dsimp only
  obtain ⟨work,output,remn,cur,num⟩ := p
  simp (config := {decide := true}) [CPU.reg] at work output remn cur num
  cases q <;> simp only [probeAt] at pc
  all_goals refine ⟨⟨?_,?_,?_⟩,?_,?_,⟨?_,?_,?_,?_,?_⟩,⟨?_,?_,?_⟩⟩
  all_goals simp (config := {decide := true}) [probeStart,zero,runDecoded,scalar_step,Instruction.step,CPU.advance,CPU.reg,CPU.put,Probe.words,
    word,reduceWords,work,output,remn,cur,num,pc,Probe.base,readAt,BitVec.add_assoc]
  all_goals rfl

theorem setup_bound (q : Probe) (s : Crypto.RISCV64.CPU) :
    (setupEvents q s).length ≤ 3 := by
  cases q <;> exact (by decide : 3 ≤ 3)

theorem setup_public (q : Probe) (pc : s.pc = t.pc) :
    setupEvents q s = setupEvents q t := by
  cases s
  cases t
  simp only at pc
  subst_vars
  cases q <;> rfl

theorem Cursor.start_read (h : Cursor start sc l (probeAt q) i n k s) :
    let t := runDecoded (probeStart q) s
    Across start sc l i n k (readAt q) s (setupEvents q s) t ∧ Reading q l i 0 t := by
  have eff := setup_zero q h.ptrs h.pc
  have grants : DataGrants (probeStart q) s := by
    cases q <;> exact ⟨rfl,rfl,rfl,trivial⟩
  have run : Path start sc s (setupEvents q s) (runDecoded (probeStart q) s) :=
    fragment_exact h.active.placed h.active.perm (probe_checked q).1 h.pc grants
  have imp : Impact l (stack start) (memory s) (memory (runDecoded (probeStart q) s)) := by
    rw [eff.2.2.1]
    exact .refl _ _ _
  have step : Motion start sc l s (setupEvents q s) (runDecoded (probeStart q) s) :=
    ⟨run,h.active.advance run eff.1 imp.keeps,eff.1,imp⟩
  exact ⟨⟨step,eff.2.2.1,h.advance step eff.2.1 eff.2.2.2.1⟩,eff.2.2.2.2⟩

#print axioms setup_zero
#print axioms setup_bound
#print axioms setup_public
#print axioms Cursor.start_read

end Crypto.BlsPairingCheck.RISCV64
