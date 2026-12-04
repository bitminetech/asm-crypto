import Proofs.X25519Invert.X86Boundary
import Proofs.X25519Mul.X86StackEnd

namespace Crypto.X25519.Invert.X86_64

open X86
open Crypto.X86_64 (byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (loadWord saveWord load_word_effect save_word_effect execute_append)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def transfer (src dst : GPR) (inputOff outputOff loadBytes storeBytes : Nat) : List Instr :=
  [loadWord .rax src (BitVec.ofNat 64 inputOff) loadBytes,
   saveWord dst (BitVec.ofNat 64 outputOff) .rax storeBytes]

theorem transfer_effect (s : Cpu) (src dst : GPR) (inputOff outputOff loadBytes storeBytes : Nat)
    (live : s.ms = none) (kept : dst ≠ .rax) :
    let out := execute (transfer src dst inputOff outputOff loadBytes storeBytes) s
    out.mem = s.mem.writeSize .q (s.regs.get dst + BitVec.ofNat 64 outputOff)
      (s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 inputOff)) ∧ out.ms = none ∧
      (∀ r, r ≠ .rax → out.regs.get r = s.regs.get r) := by
  let loaded := step (loadWord .rax src (BitVec.ofNat 64 inputOff) loadBytes) s
  have load := load_word_effect s .rax src (BitVec.ofNat 64 inputOff) loadBytes live
  have status : loaded.ms = none := (congrArg Cpu.ms load).trans live
  have write := save_word_effect loaded dst (BitVec.ofNat 64 outputOff) .rax storeBytes status
  change (step (saveWord dst (BitVec.ofNat 64 outputOff) .rax storeBytes) loaded).mem = _ ∧
    (step (saveWord dst (BitVec.ofNat 64 outputOff) .rax storeBytes) loaded).ms = none ∧
      (∀ r, r ≠ .rax → (step (saveWord dst (BitVec.ofNat 64 outputOff) .rax storeBytes) loaded).regs.get r = s.regs.get r)
  rw [write]
  change _ ∧ loaded.ms = none ∧ _
  unfold loaded
  rw [load, Regs.get_set_same, Regs.get_set_ne _ _ _ _ kept.symm]
  exact ⟨rfl, live, fun r ways => Regs.get_set_ne _ _ _ _ ways.symm⟩

def copyPrefix (src dst : GPR) (fromOff toOff : Nat) (readLen writeLen : Nat → Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => copyPrefix src dst fromOff toOff readLen writeLen i ++
    transfer src dst (fromOff + 8 * i) (toOff + 8 * i) (readLen i) (writeLen i)

structure CopyResult (s out : Cpu) (src dst : GPR) (fromOff toOff n : Nat) : Prop where
  memory : out.mem = writes s.mem (s.regs.get dst + BitVec.ofNat 64 toOff)
    (fun i => s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i))) n
  live : out.ms = none
  regs : ∀ r, r ≠ .rax → out.regs.get r = s.regs.get r

theorem copy_prefix (s : Cpu) (src dst : GPR) (fromOff toOff : Nat) (readLen writeLen : Nat → Nat) (n : Nat)
    (running : s.ms = none) (srcKept : src ≠ .rax) (dstKept : dst ≠ .rax)
    (separate : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) - (s.regs.get dst + BitVec.ofNat 64 toOff)).toNat) :
    CopyResult s (execute (copyPrefix src dst fromOff toOff readLen writeLen n) s) src dst fromOff toOff n := by
  induction n with
  | zero => exact ⟨rfl, running, fun _ _ => rfl⟩
  | succ n ih =>
    let earlier := copyPrefix src dst fromOff toOff readLen writeLen n
    let before := execute earlier s
    have front := ih (fun i hi j => Nat.le_trans (by omega) (separate i (by omega) j))
    obtain ⟨memory, status, regs⟩ := transfer_effect before src dst (fromOff + 8 * n) (toOff + 8 * n) (readLen n) (writeLen n) front.live dstKept
    have original : before.mem.readSize .q (before.regs.get src + BitVec.ofNat 64 (fromOff + 8 * n)) =
        s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * n)) := by
      rw [front.regs src srcKept, front.memory, byteView_read64, writes_byteView, byteView_read64]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega) (separate n (by omega) j))
    simp only [copyPrefix, execute_append]
    refine ⟨?_, status, fun r away => (regs r away).trans (front.regs r away)⟩
    rw [memory, original, front.regs dst dstKept, front.memory, writes, BitVec.ofNat_add, ← BitVec.add_assoc, Nat.mul_comm n 8]

end Crypto.X25519.Invert.X86_64
