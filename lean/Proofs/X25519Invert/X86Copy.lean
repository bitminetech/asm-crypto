import Proofs.X25519Invert.X86Boundary
import Proofs.X25519Mul.X86StackEnd
import Proofs.Poly1305.X86AeadMacArgs

namespace Crypto.X25519.Invert.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (dataAccesses operandAccess byteView byteView_read64 byteView_write64)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted localAccesses data_grants_append
  load_word_accesses save_word_accesses readWord writeWord loadWord saveWord load_word_effect save_word_effect execute_append)
open Crypto.X25519.Mul.Standard.X86_64 (writes writes_byteView)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)

def transferWith (temp src dst : GPR) (inputOff outputOff loadBytes storeBytes : Nat) : List Instr :=
  [loadWord temp src (BitVec.ofNat 64 inputOff) loadBytes,
   saveWord dst (BitVec.ofNat 64 outputOff) temp storeBytes]

theorem transfer_effect_with (s : Cpu) (temp src dst : GPR) (inputOff outputOff loadBytes storeBytes : Nat)
    (live : s.ms = none) (kept : dst ≠ temp) :
    let out := execute (transferWith temp src dst inputOff outputOff loadBytes storeBytes) s
    out.mem = s.mem.writeSize .q (s.regs.get dst + BitVec.ofNat 64 outputOff)
      (s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 inputOff)) ∧ out.ms = none ∧
      (∀ r, r ≠ temp → out.regs.get r = s.regs.get r) := by
  let loaded := step (loadWord temp src (BitVec.ofNat 64 inputOff) loadBytes) s
  have load := load_word_effect s temp src (BitVec.ofNat 64 inputOff) loadBytes live
  have status : loaded.ms = none := (congrArg Cpu.ms load).trans live
  have write := save_word_effect loaded dst (BitVec.ofNat 64 outputOff) temp storeBytes status
  change (step (saveWord dst (BitVec.ofNat 64 outputOff) temp storeBytes) loaded).mem = _ ∧
    (step (saveWord dst (BitVec.ofNat 64 outputOff) temp storeBytes) loaded).ms = none ∧
      (∀ r, r ≠ temp → (step (saveWord dst (BitVec.ofNat 64 outputOff) temp storeBytes) loaded).regs.get r = s.regs.get r)
  rw [write]
  change _ ∧ loaded.ms = none ∧ _
  unfold loaded
  rw [load, Regs.get_set_same, Regs.get_set_ne _ _ _ _ kept.symm]
  exact ⟨rfl, live, fun r ways => Regs.get_set_ne _ _ _ _ ways.symm⟩

def copyPrefixWith (temp src dst : GPR) (fromOff toOff : Nat) (readLen writeLen : Nat → Nat) : Nat → List Instr
  | 0 => []
  | i + 1 => copyPrefixWith temp src dst fromOff toOff readLen writeLen i ++
    transferWith temp src dst (fromOff + 8 * i) (toOff + 8 * i) (readLen i) (writeLen i)

structure CopyResult (s out : Cpu) (src dst : GPR) (fromOff toOff n : Nat) (temp : GPR := .rax) : Prop where
  memory : out.mem = writes s.mem (s.regs.get dst + BitVec.ofNat 64 toOff)
    (fun i => s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i))) n
  live : out.ms = none
  regs : ∀ r, r ≠ temp → out.regs.get r = s.regs.get r

theorem copy_prefix_with (s : Cpu) (temp src dst : GPR) (fromOff toOff : Nat) (readLen writeLen : Nat → Nat) (n : Nat)
    (running : s.ms = none) (srcKept : src ≠ temp) (dstKept : dst ≠ temp)
    (separate : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) - (s.regs.get dst + BitVec.ofNat 64 toOff)).toNat) :
    CopyResult s (execute (copyPrefixWith temp src dst fromOff toOff readLen writeLen n) s) src dst fromOff toOff n temp := by
  induction n with
  | zero => exact ⟨rfl, running, fun _ _ => rfl⟩
  | succ n ih =>
    let earlier := copyPrefixWith temp src dst fromOff toOff readLen writeLen n
    let before := execute earlier s
    have front := ih (fun i hi j => Nat.le_trans (by omega) (separate i (by omega) j))
    obtain ⟨memory, status, regs⟩ := transfer_effect_with before temp src dst (fromOff + 8 * n) (toOff + 8 * n) (readLen n) (writeLen n) front.live dstKept
    have original : before.mem.readSize .q (before.regs.get src + BitVec.ofNat 64 (fromOff + 8 * n)) =
        s.mem.readSize .q (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * n)) := by
      rw [front.regs src srcKept, front.memory, byteView_read64, writes_byteView, byteView_read64]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega) (separate n (by omega) j))
    simp only [copyPrefixWith, execute_append]
    refine ⟨?_, status, fun r away => (regs r away).trans (front.regs r away)⟩
    rw [memory, original, front.regs dst dstKept, front.memory, writes, BitVec.ofNat_add, ← BitVec.add_assoc, Nat.mul_comm n 8]

theorem copy_grants_with (a : Authority) (s : Cpu) (temp src dst : GPR) (fromOff toOff : Nat)
    (readLen writeLen : Nat → Nat) (n : Nat)
    (live : s.ms = none) (srcKept : src ≠ temp) (dstKept : dst ≠ temp)
    (read : ∀ i < n, DataPermitted a (readWord (s.regs.get src + BitVec.ofNat 64 (fromOff + 8 * i))))
    (write : ∀ i < n, DataPermitted a (writeWord (s.regs.get dst + BitVec.ofNat 64 (toOff + 8 * i)))) :
    DataGrants a (copyPrefixWith temp src dst fromOff toOff readLen writeLen n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let prior := copyPrefixWith temp src dst fromOff toOff readLen writeLen n
    let ready := execute prior s
    have frame (k : Nat) : (execute (copyPrefixWith temp src dst fromOff toOff readLen writeLen k) s).ms = none ∧
        (∀ r, r ≠ temp → (execute (copyPrefixWith temp src dst fromOff toOff readLen writeLen k) s).regs.get r = s.regs.get r) := by
      induction k with
      | zero => exact ⟨live, fun _ _ => rfl⟩
      | succ k earlier =>
        have effect := transfer_effect_with _ temp src dst (fromOff + 8 * k) (toOff + 8 * k) (readLen k) (writeLen k) earlier.1 dstKept
        rw [copyPrefixWith, Crypto.Poly1305.X86_64.execute_append]
        exact ⟨effect.2.1, fun r neq => (effect.2.2 r neq).trans (earlier.2 r neq)⟩
    have status : ready.ms = none := (frame n).1
    let load := loadWord temp src (BitVec.ofNat 64 (fromOff + 8 * n)) (readLen n)
    let store := saveWord dst (BitVec.ofNat 64 (toOff + 8 * n)) temp (writeLen n)
    have loaded : (step load ready).regs.get dst = s.regs.get dst := by
      change (step (loadWord _ _ _ _) ready).regs.get dst = _
      rw [load_word_effect _ _ _ _ _ status, Regs.get_set_ne _ _ _ _ dstKept.symm]
      exact (frame n).2 dst dstKept
    rw [copyPrefixWith, data_grants_append]
    refine ⟨ih (fun i hi => read i (by omega)) (fun i hi => write i (by omega)), ?_⟩
    change DataGrants a [load, store] ready
    refine ⟨⟨_, load_word_accesses _ _ _ _ _, ?_⟩, ⟨_, save_word_accesses _ _ _ _ _, ?_⟩, trivial⟩
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      rw [show ready.regs.get src = s.regs.get src from (frame n).2 src srcKept]
      exact read n (by omega)
    · intro access member
      obtain rfl := List.mem_singleton.mp member
      rw [loaded]
      exact write n (by omega)

abbrev transfer := transferWith .rax
abbrev copyPrefix := copyPrefixWith .rax

abbrev transfer_effect (s : Cpu) := transfer_effect_with s .rax
abbrev copy_prefix (s : Cpu) := copy_prefix_with s .rax
abbrev copy_grants (a : Authority) (s : Cpu) := copy_grants_with a s .rax

end Crypto.X25519.Invert.X86_64
