import Proofs.Secp256k1Sign.RISCVExitCode

namespace Crypto.Secp256k1.Sign.RISCV64
open Crypto.RISCV64 (CPU Addr Reg Access Memory)
open Crypto.X25519.Invert.RISCV64 (Op scalar observations DataGrants dataGrants_append)
open Crypto.X25519.Invert.RISCV64 renaming execute → runOps

set_option maxRecDepth 27000
set_option maxHeartbeats 4500000

/-- A store does not invalidate an earlier permission to read or write. -/
theorem still_permitted (ops : List Op) (s : CPU) (a : Access) (h : a.permitted s.mem = true) :
    a.permitted (runOps ops s).mem = true := by
  induction ops generalizing s with
  | nil => exact h
  | cons op more ih =>
    apply ih (op.step s)
    cases op
    · exact Crypto.AES128CTR.RISCV64.Op.permitted_after _ s a h
    · exact h

def initialAccesses (m : Memory) : List Op → CPU → Prop
  | [],_ => True
  | op :: more,s =>
    ((op.accesses s).drop 1).all (Access.permitted m) = true ∧ initialAccesses m more (op.step s)

theorem grants_from_initial {m : Memory} {ops : List Op} {s : CPU} (h : initialAccesses m ops s)
    (still : ∀ a : Access, a.permitted m = true → a.permitted s.mem = true) : DataGrants ops s := by
  induction ops generalizing s with
  | nil => trivial
  | cons op more ih =>
    obtain ⟨here,rest⟩ := h
    refine ⟨List.all_eq_true.mpr (fun a e => still a (List.all_eq_true.mp here _ e)),ih rest ?_⟩
    exact fun a h => still_permitted [op] s a (still a h)

theorem reverse_grants (s : CPU)
    (src : ∀ i : Fin 8, (Access.read (s.reg 6 + (-8#64) + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true)
    (dst : ∀ i : Fin 8, (Access.write (s.reg 7 + BitVec.ofNat 64 i.val) .byte).permitted s.mem = true) :
    DataGrants rLoop s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [rLoop,rStart,rWord,rByte,rEnd,List.range_succ,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write,BitVec.add_assoc]
  exact ⟨by simpa [CPU.reg,BitVec.add_assoc] using src 7,by simpa [CPU.reg] using dst 0,
    by simpa [CPU.reg,BitVec.add_assoc] using src 6,by simpa [CPU.reg] using dst 1,
    by simpa [CPU.reg,BitVec.add_assoc] using src 5,by simpa [CPU.reg] using dst 2,
    by simpa [CPU.reg,BitVec.add_assoc] using src 4,by simpa [CPU.reg] using dst 3,
    by simpa [CPU.reg,BitVec.add_assoc] using src 3,by simpa [CPU.reg] using dst 4,
    by simpa [CPU.reg,BitVec.add_assoc] using src 2,by simpa [CPU.reg] using dst 5,
    by simpa [CPU.reg,BitVec.add_assoc] using src 1,by simpa [CPU.reg] using dst 6,
    by simpa [CPU.reg,BitVec.add_assoc] using src 0,by simpa [CPU.reg] using dst 7⟩

private theorem emit_word_grants (s : CPU) (r : Reg) (off : Nat)
    (dst : ∀ i : Fin 8, (Access.write (s.reg 19 + BitVec.ofNat 64 (off + i.val)) .byte).permitted s.mem = true) :
    DataGrants (emitWord r off) s := by
  apply grants_from_initial (m := s.mem) _ (fun _ h => h)
  simp (config := {decide := true}) [emitWord,emitByte,List.range_succ,initialAccesses,scalar,Op.accesses,Op.step,
    Crypto.Poly1305.RISCV64.scalar,Crypto.AES128CTR.RISCV64.Op.accesses,
    Crypto.Poly1305.RISCV64.Op.accesses,Crypto.ChaCha20.RISCV64.Op.accesses,
    Crypto.HMACSHA256.RISCV64.Op.accesses,Crypto.RISCV64.Op.accesses,
    Crypto.AES128CTR.RISCV64.Op.step,Crypto.Poly1305.RISCV64.Op.step,Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step,Crypto.RISCV64.Instruction.step,CPU.advance,CPU.put,CPU.reg,CPU.write]
  exact ⟨by simpa [CPU.reg] using dst 0,
    by simpa [CPU.reg] using dst 1,
    by simpa [CPU.reg] using dst 2,
    by simpa [CPU.reg] using dst 3,
    by simpa [CPU.reg] using dst 4,
    by simpa [CPU.reg] using dst 5,
    by simpa [CPU.reg] using dst 6,
    by simpa [CPU.reg] using dst 7⟩

theorem emit_grants (s : CPU)
    (dst : ∀ i : Fin 32, (Access.write (s.reg 19 + BitVec.ofNat 64 (32 + i.val)) .byte).permitted s.mem = true) :
    DataGrants emit s := by
  have atWord (ops : List Op) (kept : (runOps ops s).reg 19 = s.reg 19) (r : Reg) (n : Nat)
      (lo : 32 ≤ n) (hi : n ≤ 56) : DataGrants (emitWord r n) (runOps ops s) := by
    apply emit_word_grants
    intro i
    rw [kept]
    apply still_permitted
    have e : n + i.val = 32 + (n - 32 + i.val) := by omega
    rw [e]
    exact dst ⟨_,by have := i.isLt; omega⟩
  have keeps (t : CPU) (r : Reg) (n : Nat) (h : r ≠ 31#5) :
      (runOps (emitWord r n) t).reg 19 = t.reg 19 :=
    (emit_word_effect t r n h).2.2 _ (by decide)
  simp only [emit,dataGrants_append]
  refine ⟨⟨⟨atWord [] rfl 17 32 (by decide) (by decide),?_⟩,?_⟩,?_⟩
  all_goals apply atWord
  all_goals first | decide | simp (disch := decide) only [run_append,keeps]

end Crypto.Secp256k1.Sign.RISCV64
