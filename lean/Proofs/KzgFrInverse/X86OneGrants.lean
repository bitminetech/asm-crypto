import Proofs.KzgFrInverse.X86CopyProof

namespace Crypto.Kzg.FrInverse.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (DataGrants localAccesses data_grants_append execute_append)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Kzg.FrMul.X86_64 (DataPermitted)
open Crypto.X86_64 (Event)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)
open Crypto.ARM64.Imported (DataAccess)

def OneAccess (s : Cpu) (offset : Val) (write : Bool) : DataAccess :=
  ⟨write, s.regs.get (if write then .rdx else .rcx) + offset, 8⟩

theorem one_load_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩ =
      some [OneAccess s off false] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_store_seen (s : Cpu) (off : Val) (len : Nat) :
    localAccesses s ⟨.mov .q (.mem {base := some .rdx, disp := off}) (.reg .rax), len⟩ =
      some [OneAccess s off true] := by
  simp [OneAccess, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses,
    Crypto.X86_64.operandAccess, Ea.addr, Ea.offset]

theorem one_load_public (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none) :
    let op : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rcx, disp := off}), len⟩
    (step op s).rip = s.rip + BitVec.ofNat 64 len ∧
      (step op s).regs.get .rdx = s.regs.get .rdx := by
  dsimp only
  rw [step_mov_reg_mem _ _ _ live rfl]
  simp [Cpu.setReg, Cpu.setRip, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]

theorem copy_one_word_grants {a : Authority} (s : Cpu) (off : Val) (len : Nat) (live : s.ms = none)
    (read : DataPermitted a (OneAccess s off false)) (write : DataPermitted a (OneAccess s off true)) :
    DataGrants a (copyOneWord off len) s := by
  refine ⟨data_pair_grants (one_load_seen s off len) read, data_pair_grants (one_store_seen _ off len) ?_, trivial⟩
  unfold OneAccess
  change DataPermitted a ⟨true, (step _ s).regs.get .rdx + off, 8⟩
  rw [(one_load_public s off len live).2]
  exact write

set_option maxHeartbeats 900000 in
theorem copy_one_grants {a : Authority} (s : Cpu) (live : s.ms = none)
    (read : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) false))
    (write : ∀ off : Nat, off + 8 ≤ 32 → DataPermitted a (OneAccess s (BitVec.ofNat 64 off) true)) :
    DataGrants a copyOne s := by
  let t := literalCopyState s 0 3
  let u := literalCopyState t 8 4
  let v := literalCopyState u 16 4
  have preserve (z : Cpu) (off : Val) (len : Nat) (addr : Val) (write : Bool) :
      OneAccess (literalCopyState z off len) addr write = OneAccess z addr write := by
    obtain ⟨src, dst, _⟩ := literal_copy_cursors z off len
    cases write <;> simp only [OneAccess, Bool.false_eq_true, if_false, if_true, src, dst]
  rw [copyOne, data_grants_append, data_grants_append, data_grants_append]
  simp only [execute_append]
  have second := literal_copy_effect (literalCopyState s 0 3) 8 4 live
  have third := literal_copy_effect (literalCopyState (literalCopyState s 0 3) 8 4) 16 4 live
  rw [literal_copy_effect s 0 3 live, second, third]
  have grant (state : Cpu) (off : Nat) (len : Nat) (fit : off + 8 ≤ 32) (alive : state.ms = none)
      (same : ∀ wr : Bool, OneAccess state (BitVec.ofNat 64 off) wr = OneAccess s (BitVec.ofNat 64 off) wr) :
      DataGrants a (copyOneWord (BitVec.ofNat 64 off) len) state :=
    copy_one_word_grants state _ len alive ((same false).symm ▸ read _ fit) ((same true).symm ▸ write _ fit)
  have recurrence (z : Cpu) (atPos : Val) (len off : Nat) (wr : Bool) :
      OneAccess (literalCopyState z atPos len) (BitVec.ofNat 64 off) wr = OneAccess z (BitVec.ofNat 64 off) wr :=
    preserve z atPos len _ wr
  exact ⟨⟨⟨grant s 0 3 (by decide) live (fun _ => rfl),
    grant t 8 4 (by decide) live (recurrence s 0 3 8)⟩,
    grant u 16 4 (by decide) live (fun wr => (recurrence t 8 4 16 wr).trans (recurrence s 0 3 16 wr))⟩,
    grant v 24 4 (by decide) live (fun wr => (recurrence u 16 4 24 wr).trans
      ((recurrence t 8 4 24 wr).trans (recurrence s 0 3 24 wr)))⟩

end Crypto.Kzg.FrInverse.X86_64
