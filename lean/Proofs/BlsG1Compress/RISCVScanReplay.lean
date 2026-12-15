import Proofs.BlsG1Compress.RISCVProgram
import Proofs.BlsFp2SignBit.RISCVStandardFold
import Proofs.BlsFp2Sgn0.RISCVExecute

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.AES128CTR.RISCV64 (Op DataGrants observations)
open Crypto.Poly1305.RISCV64 (CodeGrants)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay Loaded checkFragment fragment_replay)
open Crypto.BlsFp2Sgn0.RISCV64 (lift_execute)
open Crypto.BlsFp2SignBit.RISCV64.StandardCall (fold_step FoldFacts)

def loopCode := Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode

theorem same_loop (n : Nat) : loopCode n = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode n := rfl

def scanCode (n : Nat) : List Op := (loopCode n).map Op.core

private theorem body_core : scanBody = Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep.map Op.core := by decide +kernel

theorem scan_fragment : checkFragment riscvInstructions 40 scanBody = true := by decide +kernel

private theorem fold_grants (s : CPU) (read : (Access.read (s.reg 29#5) .double).permitted s.mem = true) :
    DataGrants scanBody s := by
  simp only [scanBody, insn, DataGrants, Op.accesses, Crypto.Poly1305.RISCV64.scalar,
    Crypto.Poly1305.RISCV64.Op.accesses, Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses,
    Crypto.RISCV64.Op.accesses, List.cons_append, List.nil_append, List.drop_succ_cons,
    List.drop_zero, List.all_cons, List.all_nil, Bool.and_true, true_and]
  change (Access.read (s.reg 29#5 + 0#64) .double).permitted s.mem = true ∧ True
  rw [BitVec.add_zero, read]
  trivial

private theorem count_last (n : Nat) (fits : n + 1 < 2 ^ 64) : BitVec.ofNat 64 (n + 1) = 1#64 ↔ n = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ofNat, Nat.mod_eq_of_lt fits]
  change n + 1 = 1 ↔ n = 0
  omega

theorem replay_append {base : Addr} {s t u : CPU} {head tail : List (List Access)}
    (first : Replay riscvInstructions base s head t) (rest : Replay riscvInstructions base t tail u) :
    Replay riscvInstructions base s (head ++ tail) u := by
  induction first with
  | nil => exact rest
  | step fetched rights _ ih => exact .step fetched rights (ih rest)

private theorem scanCode_succ (n : Nat) : scanCode (n+1) = scanBody ++ scanCode n := by
  simp only [scanCode, loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, List.replicate_succ,
    List.flatten_cons, List.map_append, body_core]

set_option maxRecDepth 14000 in
set_option maxHeartbeats 8000000 in
theorem loop_native (base : Addr) (s : CPU) (n : Nat) (fit : n < 2 ^ 64)
    (pc : s.pc = base + 40#64) (count : s.reg 7#5 = BitVec.ofNat 64 n)
    (code : Loaded riscvInstructions base s.mem) (grants : CodeGrants riscvInstructions base s)
    (reads : ∀ i < n, (Access.read (s.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted s.mem = true) :
    Replay riscvInstructions base s (observations (scanCode n) s)
      (Crypto.Poly1305.RISCV64.execute (loopCode n) s) := by
  induction n generalizing s with
  | zero => exact .nil _
  | succ n ih =>
    have first : (Access.read (s.reg 29#5) .double).permitted s.mem = true := by
      simpa only [Nat.mul_zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using reads 0 (by omega)
    have run := fragment_replay scan_fragment pc code grants (fold_grants s first)
    let next := Crypto.P256.ModAdd.RISCV64.execute scanBody s
    have effect : FoldFacts s next := by
      change FoldFacts s (Crypto.BlsFp2Sgn0.RISCV64.execute scanBody s)
      rw [body_core, lift_execute]
      exact fold_step s
    have expand : Crypto.Poly1305.RISCV64.execute (loopCode (n+1)) s = Crypto.Poly1305.RISCV64.execute (loopCode n) next := by
      change Crypto.Poly1305.RISCV64.execute (Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldStep ++ loopCode n) s = _
      rw [Crypto.X25519.Add.RISCV64.execute_append]
      rfl
    have seen : observations (scanCode (n+1)) s = observations scanBody s ++ observations (scanCode n) next := by
      rw [scanCode_succ, Crypto.AES128CTR.RISCV64.observations_append]
      rfl
    rw [expand, seen]
    cases n with
    | zero => simpa [scanCode, loopCode, Crypto.BlsFp2SignBit.RISCV64.StandardCall.foldCode, observations] using run
    | succ left =>
      have notLast : s.reg 7#5 ≠ 1#64 := by
        rw [count]
        exact fun h => (by omega : left + 1 ≠ 0) ((count_last _ fit).mp h)
      have nextPC : next.pc = base + 40#64 := by rw [effect.pc, if_neg notLast, pc]
      have nextCount : next.reg 7#5 = BitVec.ofNat 64 (left + 1) := by
        rw [effect.count, count, BitVec.ofNat_add]
        exact BitVec.add_sub_cancel _ _
      have nextReads (i : Nat) (inside : i < left + 1) :
          (Access.read (next.reg 29#5 + BitVec.ofNat 64 (8 * i)) .double).permitted next.mem = true := by
        rw [effect.memory, effect.cursor, BitVec.add_assoc, ← BitVec.ofNat_add]
        have off : 8 + 8 * i = 8 * (i + 1) := by omega
        rw [off]
        exact reads (i+1) (by omega)
      have nextGrants : CodeGrants riscvInstructions base next := ⟨grants.align, effect.memory.symm ▸ grants.executable⟩
      exact replay_append run (ih next (by omega) nextPC nextCount (effect.memory.symm ▸ code) nextGrants nextReads)

end Crypto.BlsG1Compress.RISCV64
