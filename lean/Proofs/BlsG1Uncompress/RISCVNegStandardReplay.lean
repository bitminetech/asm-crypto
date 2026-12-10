import Proofs.BlsFpNeg.RISCV64StandardGenericPath
import Proofs.BlsG1Uncompress.RISCVNegStandardSetup

set_option maxRecDepth 20000
set_option maxHeartbeats 6000000

namespace Crypto.BlsG1Uncompress.RISCV64
open Crypto.RISCV64 (CPU Addr Access Reg)
open Crypto.BlsFpNeg (modulus modulusWords negateWords ethlibReference)
open Crypto.BlsFpNeg.RISCV64.Standard (entryMoves memoryWords riscvModulusOffset)
open Crypto.BlsFpNeg.RISCV64.Standard.Actual
open Crypto.Baseline (Region)
open Crypto.Poly1305.RISCV64 (CodeGrants execute)
open Crypto.AES128CTR.RISCV64 (observations runDecoded)
open Crypto.ARM64.Imported (allPerm_true_iff)

structure StandardNegActual (base : Addr) (s : CPU) where
  pc : s.pc = base
  code : Crypto.P256.ModAdd.RISCV64.Linked.Loaded Crypto.BlsFpNeg.StandardImage.riscvInstructions base s.mem
  baseAligned : base.toNat % 2 = 0
  executable : s.mem.canExec base (Crypto.Keccak256.byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions + 2) = true
  grants : EntryGrants s
  pool : memoryWords (execute entryMoves s) ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) = modulusWords
  inputBound : (memoryWords s (s.reg 10#5)).value < modulus
  resultValid : (Region.mk ((execute entryMoves s).reg 10#5) 48).Valid
  poolValid : (Region.mk ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) 48).Valid
  resultPool : (Region.mk ((execute entryMoves s).reg 10#5) 48).Disjoint
    (Region.mk ((execute entryMoves s).pc + BitVec.ofNat 64 riscvModulusOffset) 48)

theorem neg_checked : Crypto.P256.ModAdd.RISCV64.Linked.checkFragment Crypto.BlsFpNeg.StandardImage.riscvInstructions 0 genericCode = true := by decide +kernel

def negClobbers : List Reg := [5, 6, 7, 10, 11, 12, 13, 14, 15, 16, 17, 28, 29, 30, 31]

theorem standard_neg_saved (s : CPU) (r : Reg) (kept : r ∉ negClobbers) :
    (runDecoded genericCode s).reg r = s.reg r := by
  have checked : genericCode.all (fun op => op.registerTarget.all negClobbers.contains) = true := by decide +kernel
  apply Crypto.AES128CTR.RISCV64.run_keeps_register
  intro op member bad
  have included := List.all_eq_true.mp checked op member
  rw [bad, Option.all_some] at included
  exact kept (List.contains_iff_mem.mp included)

attribute [local irreducible] runDecoded genericCode memoryWords negateWords Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult

theorem standard_neg_replay {base : Addr} {s : CPU} (h : StandardNegActual base s) :
    Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions base s
      (observations genericCode s) (runDecoded genericCode s) ∧
    (runDecoded genericCode s).mem = Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult s.mem (s.reg 11#5) (negateWords (memoryWords s (s.reg 10#5))) ∧
    (runDecoded genericCode s).pc = s.reg 1#5 &&& ~~~(1#64) ∧
    (runDecoded genericCode s).reg 2#5 = s.reg 2#5 ∧ (runDecoded genericCode s).reg 10#5 = 0#64 ∧
    (negateWords (memoryWords s (s.reg 10#5))).value = ethlibReference (memoryWords s (s.reg 10#5)).bytes := by
  have executable : s.mem.canExec base (Crypto.Keccak256.byteLength Crypto.BlsFpNeg.StandardImage.riscvInstructions) = true :=
    (allPerm_true_iff _ _ _ _).mpr (fun i hi => (allPerm_true_iff _ _ _ _).mp h.executable i (by omega))
  have entry : CodeGrants Crypto.BlsFpNeg.StandardImage.riscvInstructions base s := ⟨h.baseAligned, executable⟩
  have machine := Crypto.P256.ModAdd.RISCV64.Linked.fragment_replay (bytes := Crypto.BlsFpNeg.StandardImage.riscvInstructions)
    (ops := genericCode) neg_checked (by simpa using h.pc) h.code entry (entry_grants h.grants)
  have same : Crypto.P256.ModAdd.RISCV64.execute genericCode s = runDecoded genericCode s := by
    unfold Crypto.P256.ModAdd.RISCV64.execute runDecoded
    rfl
  rw [same] at machine
  have result := entry_serial s h.pool h.inputBound h.resultValid h.poolValid h.resultPool
  rw [← generic_effect s] at result
  exact ⟨machine, result.1, result.2.1, standard_neg_saved s 2#5 (by decide), result.2.2.1, result.2.2.2⟩

theorem standard_neg_paired {base : Addr} {s t : CPU}
    (hs : StandardNegActual base s) (ht : StandardNegActual base t) (shared : EntryPublic s t) :
    ∃ events,
      events.length ≤ 5000 ∧ Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions base s events (runDecoded genericCode s) ∧
      Crypto.P256.ModAdd.RISCV64.Linked.Replay Crypto.BlsFpNeg.StandardImage.riscvInstructions base t events (runDecoded genericCode t) ∧
      (runDecoded genericCode s).mem = Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult s.mem (s.reg 11#5) (negateWords (memoryWords s (s.reg 10#5))) ∧
      (runDecoded genericCode t).mem = Crypto.BlsFpNeg.RISCV64.Standard.Actual.writeResult t.mem (t.reg 11#5) (negateWords (memoryWords t (t.reg 10#5))) ∧
      (runDecoded genericCode s).pc = s.reg 1#5 &&& ~~~(1#64) ∧
      (runDecoded genericCode t).pc = t.reg 1#5 &&& ~~~(1#64) ∧
      (runDecoded genericCode s).reg 2#5 = s.reg 2#5 ∧ (runDecoded genericCode t).reg 2#5 = t.reg 2#5 ∧
      (runDecoded genericCode s).reg 10#5 = 0#64 ∧ (runDecoded genericCode t).reg 10#5 = 0#64 ∧
      (negateWords (memoryWords s (s.reg 10#5))).value = ethlibReference (memoryWords s (s.reg 10#5)).bytes ∧
      (negateWords (memoryWords t (t.reg 10#5))).value = ethlibReference (memoryWords t (t.reg 10#5)).bytes := by
  obtain ⟨left, lm, lp, lsp, ls, lv⟩ := standard_neg_replay hs
  obtain ⟨right, rm, rp, rsp, rs, rv⟩ := standard_neg_replay ht
  rw [← entry_public shared] at right
  exact ⟨_, (by rw [Crypto.AES128CTR.RISCV64.observations_length]; decide +kernel), left, right, lm, rm, lp, rp, lsp, rsp, ls, rs, lv, rv⟩

end Crypto.BlsG1Uncompress.RISCV64
