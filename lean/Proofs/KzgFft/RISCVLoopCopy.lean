import Proofs.KzgFft.RISCVLoopCheck
import Proofs.KzgFft.RISCVLocatePair
import Proofs.BlsG1Neg.RISCV64CopyTrace
import Proofs.KzgShiftVals.RISCVSeed

set_option autoImplicit false
namespace Crypto.Kzg.Fft.RISCV64
open Crypto.Baseline
open Crypto.RISCV64 (CPU Access)
open Crypto.Poly1305.RISCV64 (CodeGrants execute DataGrants dataGrants_append)
open Crypto.Kzg.Fft.RISCV64.Linked (Replay Loaded)
open Crypto.Kzg.RootsOfUnity.Qualified.RISCV64 (Op runCode observations scalar)
open Crypto.BlsG1Neg.RISCV64 (copyWord copyIterations copy_word_effect copy_word_events copyEvents copyEventsSeries)
open Crypto.Kzg.BatchInverse (exec_of_perm)
set_option maxRecDepth 27000
set_option maxHeartbeats 3000000

variable {c : Context} {s : CPU}

theorem word_path (scale : Bool)
    (pc : s.pc = c.base + BitVec.ofNat 64 (bodyAt scale))
    (code : Loaded (images c.base) s.mem)
    (exec : CodeGrants Image.riscvInstructions c.base s)
    (g : DataGrants copyWord s) :
    c.Path s (copyEvents s.pc (s.reg 29#5) (s.reg 30#5)) (execute copyWord s) := by
  rw [← copy_word_events]
  exact Linked.fragment_replay (main_checked c.base (loop_check scale).2) pc code exec g

theorem loop_path (scale : Bool) (n : Nat) (fits : n < 2^64)
    (pc : 0 < n → s.pc = c.base + BitVec.ofNat 64 (bodyAt scale))
    (count : s.reg 7#5 = BitVec.ofNat 64 n)
    (code : Loaded (images c.base) s.mem)
    (exec : CodeGrants Image.riscvInstructions c.base s)
    (g : DataGrants (copyIterations n) s) :
    c.Path s (copyEventsSeries s.pc (s.reg 29#5) (s.reg 30#5) n) (execute (copyIterations n) s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    rw [copyIterations,dataGrants_append] at g
    have step := word_path (c := c) scale (pc (by omega)) code exec g.1
    let u := execute copyWord s
    obtain ⟨_,src,dst,ctr,next⟩ := copy_word_effect s
    have rem : u.reg 7#5 = BitVec.ofNat 64 n := by
      rw [show u.reg 7#5 = _ from ctr,count,BitVec.ofNat_add]
      exact BitVec.add_sub_cancel _ _
    have site (pos : 0 < n) : u.pc = s.pc := by
      have again : s.reg 7#5 ≠ 1#64 := by
        intro one
        have v := congrArg BitVec.toNat (count.symm.trans one)
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fits] at v
        omega
      rw [show u.pc = _ from next,if_neg again]
    have tail := ih (s := u) (by omega) (fun pos => (site pos).trans (pc (by omega))) rem
      (step.keeps_code code) ⟨exec.align,(exec_of_perm step.keeps_permissions _ _).trans exec.executable⟩ g.2
    rw [copyIterations,Crypto.X25519.Add.RISCV64.execute_append,copyEventsSeries]
    have eq : copyEventsSeries u.pc (u.reg 29#5) (u.reg 30#5) n =
        copyEventsSeries s.pc (s.reg 29#5 + 8#64) (s.reg 30#5 + 8#64) n := by
      rw [show u.reg 29#5 = _ from src,show u.reg 30#5 = _ from dst]
      by_cases z : n = 0
      · subst n;rfl
      · rw [site (by omega)]
    rw [eq] at tail
    exact step.append tail

#print axioms loop_path
end Crypto.Kzg.Fft.RISCV64
