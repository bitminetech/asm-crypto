import Proofs.Ed25519Verify.RISCV64ScalarRun

namespace Crypto.Ed25519.Verify.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Ed25519.PublicKey.RISCV64 (observePolyCode)
open Crypto.Poly1305.RISCV64 (execute execute_append scalar)
open private wordCheck_invariant unsigned_branch from Proofs.Ed25519Verify.RISCV64ScalarGate

set_option maxRecDepth 16000 in
theorem scalar_trace_public {base : Addr} {s t : CPU}
    (pcL : s.pc = base + 78#64) (pcR : t.pc = base + 78#64)
    (addr : s.reg 18#5 = t.reg 18#5)
    (left : ∀ i, signatureWord (orderSetupState s) i = signatureWord (orderSetupState t) i)
    (right : ∀ i, orderWord (orderSetupState s) i = orderWord (orderSetupState t) i) :
    observePolyCode (scalarCode s) s = observePolyCode (scalarCode t) t := by
  have scan {n : Nat} (bound : n ≤ 4) {u v : CPU}
      (uPC : u.pc = base + BitVec.ofNat 64 (150 - 16 * n))
      (vPC : v.pc = base + BitVec.ofNat 64 (150 - 16 * n))
      (sig : u.reg 18#5 = v.reg 18#5) (table : u.reg 28#5 = v.reg 28#5)
      (lhs : ∀ i, signatureWord u i = signatureWord v i)
      (rhs : ∀ i, orderWord u i = orderWord v i) :
      observePolyCode (scanCode (scalarPositions n) u) u = observePolyCode (scanCode (scalarPositions n) v) v := by
    induction n generalizing u v with
    | zero =>
      change [[Access.fetch u.pc 2]] = [[Access.fetch v.pc 2]]
      rw [uPC, vPC]
    | succ n recurse =>
      let i : Fin 4 := ⟨n, by omega⟩
      have ps : scalarPositions (n + 1) = i :: scalarPositions n := by
        have hn : n ≤ 3 := by omega
        interval_cases n <;> rfl
      have loc : scalarWordSite i = 150 - 16 * (n + 1) := by
        change 86 + 16 * (3 - n) = _
        omega
      have uSite : u.pc = base + BitVec.ofNat 64 (scalarWordSite i) := loc.symm ▸ uPC
      have vSite : v.pc = base + BitVec.ofNat 64 (scalarWordSite i) := loc.symm ▸ vPC
      let a := execute (wordLoad i) u
      let b := execute (wordLoad i) v
      have pcs : u.pc = v.pc := uPC.trans vPC.symm
      have words : observePolyCode (firstCompare i) u = observePolyCode (firstCompare i) v := by
        simp (config := {decide := true}) [observePolyCode, firstCompare, wordLoad, lessEdge, scalar,
          Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses,
          Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Op.accesses,
          Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
          Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
          CPU.reg, CPU.put, CPU.advance, pcs]
        exact ⟨sig, table⟩
      rw [ps, scanCode, scanCode, ← lhs i, ← rhs i]
      by_cases less : (signatureWord u i).toNat < (orderWord u i).toNat
      · simpa only [if_pos less] using words
      · simp only [if_neg less]
        have noL : (execute (firstCompare i) u).pc = u.pc + 12#64 := by
          rw [firstCompare, execute_append]
          change ((lessEdge i).step a).pc = _
          unfold lessEdge
          rw [unsigned_branch, (wordLoad_effect i u).left, (wordLoad_effect i u).right, if_neg less]
          change a.pc + 4#64 = _
          rw [(wordLoad_effect i u).ctrl, BitVec.add_assoc]
          rfl
        have noR : (execute (firstCompare i) v).pc = v.pc + 12#64 := by
          have lessR : ¬(signatureWord v i).toNat < (orderWord v i).toNat := by simpa only [lhs i, rhs i] using less
          rw [firstCompare, execute_append]
          change ((lessEdge i).step b).pc = _
          unfold lessEdge
          rw [unsigned_branch, (wordLoad_effect i v).left, (wordLoad_effect i v).right, if_neg lessR]
          change b.pc + 4#64 = _
          rw [(wordLoad_effect i v).ctrl, BitVec.add_assoc]
          rfl
        have test : observePolyCode (firstCompare i ++ [greaterEdge i]) u =
            observePolyCode (firstCompare i ++ [greaterEdge i]) v := by
          rw [observeAppend, observeAppend, words]
          change _ ++ [[Access.fetch (execute (firstCompare i) u).pc 4]] =
            _ ++ [[Access.fetch (execute (firstCompare i) v).pc 4]]
          rw [noL, noR, pcs]
        by_cases equal : signatureWord u i = orderWord u i
        · simp only [if_pos equal]
          rw [observeAppend (firstCompare i ++ [greaterEdge i]),
            observeAppend (firstCompare i ++ [greaterEdge i]), test]
          have eu : execute (firstCompare i ++ [greaterEdge i]) u = wordCheck i u := by
            unfold wordCheck
            rw [if_neg less, firstCompare, List.append_assoc, execute_append]
            rfl
          have ev : execute (firstCompare i ++ [greaterEdge i]) v = wordCheck i v := by
            have lessR : ¬(signatureWord v i).toNat < (orderWord v i).toNat := by simpa only [lhs i, rhs i] using less
            unfold wordCheck
            rw [if_neg lessR, firstCompare, List.append_assoc, execute_append]
            rfl
          rw [eu, ev]
          have shapeL := wordCheck_effect i base u uSite
          have shapeR := wordCheck_effect i base v vSite
          have advance : scalarWordSite i + 16 = 150 - 16 * n := by rw [loc]; omega
          have equalR : signatureWord v i = orderWord v i := by rw [← lhs i, ← rhs i]; exact equal
          congr 1
          exact recurse (by omega)
            (by rw [shapeL.pc, equal, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _), advance])
            (by rw [shapeR.pc, equalR, if_neg (Nat.lt_irrefl _), if_neg (Nat.lt_irrefl _), advance])
            (shapeL.signature.trans (sig.trans shapeR.signature.symm))
            (shapeL.table.trans (table.trans shapeR.table.symm))
            (fun j => (wordCheck_invariant uSite j).1.trans ((lhs j).trans (wordCheck_invariant vSite j).1.symm))
            (fun j => (wordCheck_invariant uSite j).2.trans ((rhs j).trans (wordCheck_invariant vSite j).2.symm))
        · simpa only [if_neg equal] using test
  rw [scalarCode, scalarCode, observeAppend, observeAppend]
  have start : observePolyCode orderSetup s = observePolyCode orderSetup t := by
    change [[Access.fetch s.pc 4], [Access.fetch (s.pc + 4#64) 4]] = [[Access.fetch t.pc 4], [Access.fetch (t.pc + 4#64) 4]]
    rw [pcL, pcR]
  rw [start]
  congr 1
  change observePolyCode (scanCode (scalarPositions 4) (orderSetupState s)) (orderSetupState s) =
    observePolyCode (scanCode (scalarPositions 4) (orderSetupState t)) (orderSetupState t)
  have ea := orderSetup_effect s
  have eb := orderSetup_effect t
  exact scan (n := 4) (by decide) (by rw [ea.1, pcL, BitVec.add_assoc]; rfl)
    (by rw [eb.1, pcR, BitVec.add_assoc]; rfl) (ea.2.2.1.trans (addr.trans eb.2.2.1.symm))
    (by change (orderSetupState s).reg 28 = (orderSetupState t).reg 28; rw [ea.2.1, eb.2.1, pcL, pcR]) left right

end Crypto.Ed25519.Verify.RISCV64
