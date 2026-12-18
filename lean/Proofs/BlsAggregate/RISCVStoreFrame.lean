import Proofs.BlsAggregate.RISCVSetup
import Proofs.AES128CTR.RISCV64RegisterFrame

set_option maxRecDepth 20000
set_option maxHeartbeats 3900000

namespace Crypto.BlsAggregate.RISCV64

open Crypto.BlsAggregate.Image
open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.AES128CTR.RISCV64 (Op runDecoded run_keeps_register)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsFp12Conjugate.RISCV64 (copyLoop runCopy)
open Crypto.BlsG1Uncompress.RISCV64 (zeroLoop zeroCycle)

def OneSite.loopOffset : OneSite → Nat
  | .infinityX => 90
  | .infinityY => 144

def zeroOffset : ZeroSite → Nat
  | .infinityX => 108
  | .infinityYZ => 162

def keep (r : Reg) := r = 2#5 ∨ r = 18#5 ∨ r = 19#5 ∨ r = 20#5

theorem copy_saved (s : CPU) (n : Nat) (r : Reg) (h : keep r) :
    (runCopy s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Eq.trans (run_keeps_register copyLoop (runCopy s n) r ?_) ih
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem one_saved (site : OneSite) (s : CPU) (r : Reg) (h : keep r) :
    (runCopy (execute site.setup s) 6).reg r = s.reg r := by
  rewrite [copy_saved _ _ _ h]
  apply run_keeps_register
  cases site <;> rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem zero_loop_saved (s : CPU) (n : Nat) (r : Reg) (h : keep r) :
    (zeroLoop s n).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Eq.trans (run_keeps_register zeroCycle (zeroLoop s n) r ?_) ih
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem zero_saved (site : ZeroSite) (s : CPU) (r : Reg) (h : keep r) :
    (zeroLoop (execute (zeroSetup site) s) site.words).reg r = s.reg r := by
  rewrite [zero_loop_saved _ _ _ h]
  apply run_keeps_register
  cases site <;> rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

theorem one_setup_pc (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset) :
    (execute site.setup s).pc = base + BitVec.ofNat 64 site.loopOffset := by
  cases site <;>
    change s.pc + 4#64 + 4#64 + 4#64 + _ + 2#64 = _ <;>
    rw [pc] <;> simp only [BitVec.add_assoc] <;> rfl

theorem zero_setup_pc (site : ZeroSite) (s : CPU) :
    (execute (zeroSetup site) s).pc = s.pc + 6#64 := by
  change s.pc + 4#64 + 2#64 = _
  rw [BitVec.add_assoc]; rfl

theorem one_store_exit (site : OneSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 site.offset)
    (sourceValid : (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6).Valid)
    (destValid : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Valid)
    (separate : (Crypto.BlsFp12Conjugate.copiedRegion (site.destination s) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (base + BitVec.ofNat 64 riscvOneDelta.toNat) 6)) :
    (runCopy (execute site.setup s) 6).pc = base + BitVec.ofNat 64 (site.loopOffset + 18) := by
  let ready := execute site.setup s
  have facts := setup_effect site base s pc
  have destination : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Valid
    rw [facts.dest]; exact destValid
  have source : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6).Valid := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6).Valid
    rw [facts.source]; exact sourceValid
  have apart : (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.target ready) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (Crypto.BlsFp12Conjugate.RISCV64.source ready) 6) := by
    change (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 30#5) 6).Disjoint
      (Crypto.BlsFp12Conjugate.copiedRegion (ready.reg 29#5) 6)
    rw [facts.dest, facts.source]; exact separate
  have effect := Crypto.BlsFp2Mul.RISCV64.copy_six ready facts.count destination source (Or.inr apart) 6 (by decide)
  rw [effect.pc, if_pos rfl, one_setup_pc site base s pc, BitVec.add_assoc, ← BitVec.ofNat_add]

theorem zero_store_exit (site : ZeroSite) (base : Addr) (s : CPU)
    (pc : s.pc = base + BitVec.ofNat 64 (zeroOffset site)) :
    let out := zeroLoop (execute (zeroSetup site) s) site.words
    out.pc = base + BitVec.ofNat 64 (zeroOffset site + 18) ∧ out.reg 2#5 = s.reg 2#5 := by
  have endPc := (zero_prefix site _ (zero_setup_effect site s).count site.words (Nat.le_refl _)).2.2.2
  constructor
  · rw [endPc, if_pos rfl, zero_setup_pc, pc, BitVec.add_assoc, BitVec.add_assoc]
    cases site <;> rfl
  · exact zero_saved site s 2#5 (.inl rfl)

#print axioms copy_saved
#print axioms one_saved
#print axioms zero_loop_saved
#print axioms zero_saved
#print axioms one_setup_pc
#print axioms zero_setup_pc
#print axioms one_store_exit
#print axioms zero_store_exit

end Crypto.BlsAggregate.RISCV64
