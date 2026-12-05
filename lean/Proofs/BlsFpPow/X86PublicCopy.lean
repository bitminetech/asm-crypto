import Proofs.BlsFpPow.X86PublicBasics

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (execute_append loadWord saveWord load_word_effect save_word_effect localAccesses)
open Crypto.X25519.Invert.X86_64 (copyPrefix transfer transfer_effect)
open Crypto.X25519.Mul.X86_64 (publicEvents publicEvents_append)

private theorem transfer_position (s : Cpu) (off readLen writeLen : Nat) (live : s.ms = none) :
    (execute (transfer .rcx .rdx off off readLen writeLen) s).rip =
      s.rip + BitVec.ofNat 64 (readLen + writeLen) := by
  let offset := BitVec.ofNat 64 off
  let loaded := step (loadWord .rax .rcx offset readLen) s
  have read := load_word_effect s .rax .rcx offset readLen live
  have active : loaded.ms = none := (congrArg Cpu.ms read).trans live
  change (step (saveWord .rdx offset .rax writeLen) loaded).rip = _
  rw [save_word_effect _ _ _ _ _ active]
  change loaded.rip + BitVec.ofNat 64 writeLen = _
  rw [congrArg Cpu.rip read, BitVec.add_assoc, ← BitVec.ofNat_add]

private theorem transfer_observe (s : Cpu) (off readLen writeLen : Nat) (live : s.ms = none) :
    publicEvents (transfer .rcx .rdx off off readLen writeLen) s =
      [(s.rip, loadWord .rax .rcx (BitVec.ofNat 64 off) readLen,
        [⟨false, s.regs.get .rcx + BitVec.ofNat 64 off, 8⟩]),
        (s.rip + BitVec.ofNat 64 readLen, saveWord .rdx (BitVec.ofNat 64 off) .rax writeLen,
        [⟨true, s.regs.get .rdx + BitVec.ofNat 64 off, 8⟩])] := by
  let offset := BitVec.ofNat 64 off
  let loaded := step (loadWord .rax .rcx offset readLen) s
  have value := load_word_effect s .rax .rcx offset readLen live
  have atStore : loaded.rip = s.rip + BitVec.ofNat 64 readLen := congrArg Cpu.rip value
  have dst : loaded.regs.get .rdx = s.regs.get .rdx := by
    rw [show loaded = _ from value, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rdx)]
  have readAccess : localAccesses s (loadWord .rax .rcx offset readLen) =
      some [⟨false, s.regs.get .rcx + offset, 8⟩] := by
    simp (config := {decide := true}) [loadWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.Ea.addr, X86.Ea.offset,
      Crypto.ChaCha20.X86_64.fromReg]
  have writeAccess : localAccesses loaded (saveWord .rdx offset .rax writeLen) =
      some [⟨true, loaded.regs.get .rdx + offset, 8⟩] := by
    simp (config := {decide := true}) [saveWord, localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
      Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, X86.Ea.addr, X86.Ea.offset,
      Crypto.ChaCha20.X86_64.fromReg]
  change [(s.rip, loadWord .rax .rcx offset readLen, (localAccesses s (loadWord .rax .rcx offset readLen)).getD []),
    (loaded.rip, saveWord .rdx offset .rax writeLen,
      (localAccesses loaded (saveWord .rdx offset .rax writeLen)).getD [])] = _
  rw [readAccess, writeAccess, atStore, dst]
  rfl

private theorem copy_prefix_public (readLen writeLen : Nat → Nat) (n : Nat) {s t : Cpu}
    (ls : s.ms = none) (lt : t.ms = none) (pc : s.rip = t.rip)
    (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    let ops := copyPrefix .rcx .rdx 0 0 readLen writeLen n
    publicEvents ops s = publicEvents ops t ∧
    (execute ops s).ms = none ∧ (execute ops t).ms = none ∧
    (execute ops s).rip = (execute ops t).rip ∧
    (execute ops s).regs.get .rcx = (execute ops t).regs.get .rcx ∧
    (execute ops s).regs.get .rdx = (execute ops t).regs.get .rdx := by
  induction n with
  | zero => exact ⟨rfl, ls, lt, pc, src, dst⟩
  | succ n ih =>
    let ops := copyPrefix .rcx .rdx 0 0 readLen writeLen n
    let s' := execute ops s
    let t' := execute ops t
    let off := 0 + 8 * n
    let tail := transfer .rcx .rdx off off (readLen n) (writeLen n)
    obtain ⟨events, ls', lt', pc', src', dst'⟩ := ih
    have left := transfer_effect s' .rcx .rdx off off (readLen n) (writeLen n) ls' (by decide)
    have right := transfer_effect t' .rcx .rdx off off (readLen n) (writeLen n) lt' (by decide)
    change publicEvents (ops ++ tail) s = publicEvents (ops ++ tail) t ∧
      (execute (ops ++ tail) s).ms = none ∧ (execute (ops ++ tail) t).ms = none ∧
      (execute (ops ++ tail) s).rip = (execute (ops ++ tail) t).rip ∧
      (execute (ops ++ tail) s).regs.get .rcx = (execute (ops ++ tail) t).regs.get .rcx ∧
      (execute (ops ++ tail) s).regs.get .rdx = (execute (ops ++ tail) t).regs.get .rdx
    rw [publicEvents_append ops tail s, publicEvents_append ops tail t, execute_append, execute_append]
    refine ⟨?_, left.2.1, right.2.1, ?_,
      (left.2.2 .rcx (by decide)).trans (src'.trans (right.2.2 .rcx (by decide)).symm),
      (left.2.2 .rdx (by decide)).trans (dst'.trans (right.2.2 .rdx (by decide)).symm)⟩
    · rw [events, transfer_observe s' off _ _ ls', transfer_observe t' off _ _ lt', pc', src', dst']
    · rw [transfer_position s' off _ _ ls', transfer_position t' off _ _ lt', pc']

theorem static_copy_public {s t : Cpu} (ls : s.ms = none) (lt : t.ms = none)
    (pc : s.rip = t.rip) (src : s.regs.get .rcx = t.regs.get .rcx) (dst : s.regs.get .rdx = t.regs.get .rdx) :
    publicEvents staticCopy s = publicEvents staticCopy t :=
  (copy_prefix_public _ _ 6 ls lt pc src dst).1

end Crypto.BlsFpPow.X86_64
