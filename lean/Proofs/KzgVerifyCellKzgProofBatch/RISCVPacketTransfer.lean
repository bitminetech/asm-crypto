import Proofs.KzgVerifyCellKzgProofBatch.RISCVPacketWords
import Proofs.KzgVerifyImpl.RISCVCopyReplay

set_option autoImplicit false
set_option maxRecDepth 48000
set_option maxHeartbeats 6200000
namespace Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing

open Crypto.RISCV64 (CPU Access)
open Crypto.Kzg.BatchImages.CellRoutine.RISCV64
open Crypto.Kzg.VerifyImpl.RISCV64 (copyCycle cycleEvents cycle_effect word_copy_grants scalar)
open Crypto.BlsG1Mul.Standard.RISCV64 (copyPrefix)
open Crypto.BlsFp12Conjugate (copyWords)
open Crypto.AES128CTR.RISCV64 (public_final_fetch)
open Crypto.Poly1305.RISCV64 (PublicFlow)
open Blocks (Context Installed Path)

def start (power : Bool) : Nat := if power then 1208 else 1170

theorem copy_linked (power : Bool) :
    Placed.checkFragment .verify (start power) copyCycle = true := by
  cases power <;> decide +kernel

structure Transfer (c : Context) (power : Bool) (s : CPU) : Prop where
  pc : s.pc = c.base + BitVec.ofNat 64 (start power)
  image : Installed c s
  count : s.reg 7 = BitVec.ofNat 64 (words power)
  rights : VerifyImpl.RISCV64.Grants s (words power)
  src : (copySource power s).Valid
  dst : (copyDest power s).Valid
  sep : (copyDest power s).Disjoint (copySource power s)

variable {c : Context} {power : Bool} {s t : CPU}

theorem permitted {events} (path : Path c s events t) (a : Access)
    (allowed : a.permitted s.mem = true) : a.permitted t.mem = true := by
  induction path with
  | nil => exact allowed
  | @step s t op events fetched grants tail ih => exact ih (op.permitted_after s a allowed)

theorem Transfer.run (h : Transfer c power s) (n : Nat) (bound : n ≤ words power) :
    Path c s (cycleEvents s n) (copyPrefix s n) := by
  induction n with
  | zero => exact .nil s
  | succ n ih =>
    have path := ih (by omega)
    obtain ⟨ready,code⟩ := Blocks.keep path h.image
    have p := copy_prefix_registers power s h.count n (by omega)
    have here : (copyPrefix s n).pc = c.base + BitVec.ofNat 64 (start power) := by
      rw [p.pc,if_pos (by omega),BitVec.add_zero,h.pc]
    obtain ⟨rd,wr⟩ := h.rights n bound
    have data := word_copy_grants (copyPrefix s n) (by rw [p.source];exact permitted (c := c) path _ rd)
      (by rw [p.dest];exact permitted (c := c) path _ wr)
    rw [cycleEvents,cycle_effect]
    exact path.append (Placed.fragment_replay (copy_linked power) here ready code data)

theorem Transfer.result (h : Transfer c power s) :
    let t := copyPrefix s (words power)
    t.mem = copyWords s.mem (s.reg 30) (s.reg 29) (words power) ∧
    t.pc = c.base + (if power then 1226#64 else 1188#64) ∧
    Arrays.Keep s t ∧ t.reg 26 = s.reg 26 := by
  have p := copy_prefix_registers power s h.count _ le_rfl
  refine ⟨copy_prefix_memory power s h.count h.dst h.src h.sep _ le_rfl,?_,?_,?_⟩
  · rw [p.pc,if_neg (Nat.lt_irrefl _),h.pc,BitVec.add_assoc]
    cases power <;> rfl
  · unfold Arrays.Keep
    repeat' first | constructor | apply p.frame <;> decide
  · apply p.frame <;> decide

theorem Transfer.paired (h : Transfer c power s) (g : Transfer c power t)
    (src : s.reg 29#5 = t.reg 29#5) (dst : s.reg 30#5 = t.reg 30#5)
    (n : Nat) (bound : n ≤ words power) : cycleEvents s n = cycleEvents t n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [cycleEvents,cycleEvents,ih (by omega)]
    have a := copy_prefix_registers power s h.count n (by omega)
    have b := copy_prefix_registers power t g.count n (by omega)
    have same : PublicFlow [29#5,30#5] (copyPrefix s n) (copyPrefix t n) := by
      refine ⟨by rw [a.pc,b.pc,h.pc,g.pc],?_⟩
      intro r hr
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hr
      rcases hr with rfl | rfl
      · rw [a.source,b.source,src]
      · rw [a.dest,b.dest,dst]
    exact congrArg (List.append (cycleEvents t n)) (public_final_fetch
      (ops := copyCycle.take 5) (last := scalar (.branch .ne 7 0 (-14#64)) 4)
      (by decide +kernel) same (by intro; rfl))

#print axioms copy_linked
#print axioms permitted
#print axioms Transfer.run
#print axioms Transfer.result
#print axioms Transfer.paired
end Crypto.Kzg.VerifyCellKzgProofBatch.RISCV64.Entrance.Packing
