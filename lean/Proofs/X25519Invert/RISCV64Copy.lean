import Proofs.X25519Invert.RISCV64Boundary

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Addr Access)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_outside read64_eq_of_cells)

def transfer (src dst : Reg) (readOff writeOff : Nat) (loadBytes storeBytes : Nat) : List Op :=
  [scalar (.load .double 5#5 src (BitVec.ofNat 64 readOff)) loadBytes,
   scalar (.store .double 5#5 dst (BitVec.ofNat 64 writeOff)) storeBytes]

theorem transfer_effect (s : CPU) (src dst : Reg) (readOff writeOff loadBytes storeBytes : Nat)
    (other : dst ≠ 5#5) :
    let out := execute (transfer src dst readOff writeOff loadBytes storeBytes) s
    out.pc = s.pc + BitVec.ofNat 64 (loadBytes + storeBytes) ∧
      out.mem = s.mem.write64 (s.reg dst + BitVec.ofNat 64 writeOff)
        (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff)) ∧
      (∀ r, r ≠ 5#5 → out.reg r = s.reg r) := by
  simp only [transfer, execute, List.foldl_cons, List.foldl_nil, scalar, Op.step, Crypto.AES128CTR.RISCV64.Op.step,
    Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step, Crypto.ChaCha20.RISCV64.Op.step,
    Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step, Crypto.RISCV64.Width.load, Crypto.RISCV64.Width.store,
    Crypto.RISCV64.reg_put, Crypto.RISCV64.pc_put, Crypto.RISCV64.pc_advance]
  have stable (r : Reg) (held : r ≠ 5#5) : ((s.advance loadBytes).put 5#5
      (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff))).reg r = s.reg r := by
    by_cases z : r = 0#5
    · subst r; rfl
    · simp [Crypto.RISCV64.reg_put, held, z]
  refine ⟨?_, ?_, ?_⟩
  · simp [CPU.write, BitVec.ofNat_add, BitVec.add_assoc]
  · by_cases z : dst = 0#5 <;> simp [CPU.write, CPU.advance, CPU.put, CPU.reg, z, other]
  · intro r retained
    exact stable r retained

def copyPrefix (src dst : Reg) (fromOff toOff loadBytes storeBytes : Nat) : Nat → List Op
  | 0 => []
  | n + 1 => copyPrefix src dst fromOff toOff loadBytes storeBytes n ++
      transfer src dst (fromOff + 8 * n) (toOff + 8 * n) loadBytes storeBytes

private theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

structure CopyResult (s out : CPU) (src dst : Reg) (fromOff toOff n : Nat) : Prop where
  memory : out.mem = writeWords s.mem (s.reg dst + BitVec.ofNat 64 toOff)
    (fun i => s.mem.read64 (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i))) n
  regs : ∀ r, r ≠ 5#5 → out.reg r = s.reg r

theorem copy_prefix (s : CPU) (src dst : Reg) (fromOff toOff loadBytes storeBytes n : Nat)
    (srcKept : src ≠ 5#5) (dstKept : dst ≠ 5#5)
    (separate : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.reg src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) - (s.reg dst + BitVec.ofNat 64 toOff)).toNat) :
    CopyResult s (execute (copyPrefix src dst fromOff toOff loadBytes storeBytes n) s) src dst fromOff toOff n := by
  induction n with
  | zero => exact ⟨rfl, fun _ _ => rfl⟩
  | succ n ih =>
    let earlier := copyPrefix src dst fromOff toOff loadBytes storeBytes n
    let before := execute earlier s
    have front := ih (fun i hi j => Nat.le_trans (by omega) (separate i (by omega) j))
    obtain ⟨_, memory, regs⟩ := transfer_effect before src dst (fromOff + 8 * n) (toOff + 8 * n) loadBytes storeBytes dstKept
    have original : before.mem.read64 (before.reg src + BitVec.ofNat 64 (fromOff + 8 * n)) =
        s.mem.read64 (s.reg src + BitVec.ofNat 64 (fromOff + 8 * n)) := by
      rw [front.regs src srcKept, front.memory]
      apply read64_eq_of_cells
      intro j
      exact writeWords_outside _ _ _ _ _ (Nat.le_trans (by omega) (separate n (by omega) j))
    simp only [copyPrefix, execute_append]
    refine ⟨?_, fun r away => (regs r away).trans (front.regs r away)⟩
    rw [memory, original, front.regs dst dstKept, front.memory, writeWords, BitVec.ofNat_add, ← BitVec.add_assoc]

theorem permit (p : Addr) (m : Arm64.Memory) (aligned : p.toNat % 8 = 0)
    (read : m.canRead p 8 = true) : (Access.read p .double).permitted m = true := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, read]

theorem permit_write (p : Addr) (m : Arm64.Memory) (aligned : p.toNat % 8 = 0)
    (write : m.canWrite p 8 = true) : (Access.write p .double).permitted m = true := by
  simp [Access.permitted, Crypto.RISCV64.Width.bytes, aligned, write]

private theorem advance_regs (s : CPU) (n : Nat) (r : Reg) : (s.advance n).reg r = s.reg r := rfl

private theorem transfer_grants (s : CPU) (src dst : Reg) (readOff writeOff loadBytes storeBytes : Nat)
    (dstKept : dst ≠ 5#5)
    (read : (Access.read (s.reg src + BitVec.ofNat 64 readOff) .double).permitted s.mem = true)
    (write : (Access.write (s.reg dst + BitVec.ofNat 64 writeOff) .double).permitted s.mem = true) :
    DataGrants (transfer src dst readOff writeOff loadBytes storeBytes) s := by
  let loaded := (s.advance loadBytes).put 5#5 (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff))
  have dstSame : loaded.reg dst = s.reg dst := by
    change ((s.advance loadBytes).put 5#5 (s.mem.read64 (s.reg src + BitVec.ofNat 64 readOff))).reg dst = _
    by_cases zero : dst = 0#5
    · subst dst; rfl
    · simp [Crypto.RISCV64.reg_put, dstKept, zero, advance_regs]
  have extended : (Access.write (loaded.reg dst + BitVec.ofNat 64 writeOff) .double).permitted loaded.mem = true := by
    rw [dstSame]
    exact write
  change ((_ && true) = true) ∧ ((_ && true) = true) ∧ True
  simp only [Bool.and_true]
  exact ⟨read, extended, trivial⟩

theorem copy_grants (s : CPU) (src dst : Reg) (fromOff toOff loadBytes storeBytes n : Nat)
    (srcKept : src ≠ 5#5) (dstKept : dst ≠ 5#5)
    (readAligned : ∀ i < n, (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i)).toNat % 8 = 0)
    (writeAligned : ∀ i < n, (s.reg dst + BitVec.ofNat 64 (toOff + 8 * i)).toNat % 8 = 0)
    (read : ∀ i < n, s.mem.canRead (s.reg src + BitVec.ofNat 64 (fromOff + 8 * i)) 8 = true)
    (write : ∀ i < n, s.mem.canWrite (s.reg dst + BitVec.ofNat 64 (toOff + 8 * i)) 8 = true)
    (separate : ∀ i < n, ∀ j : Fin 8, 8 * n ≤
      ((s.reg src + BitVec.ofNat 64 (fromOff + 8 * i) + BitVec.ofNat 64 j.val) - (s.reg dst + BitVec.ofNat 64 toOff)).toNat) :
    DataGrants (copyPrefix src dst fromOff toOff loadBytes storeBytes n) s := by
  induction n with
  | zero => trivial
  | succ n ih =>
    let cur := execute (copyPrefix src dst fromOff toOff loadBytes storeBytes n) s
    have separate' (i : Nat) (h : i < n) (j : Fin 8) := Nat.le_trans (by omega : 8 * n ≤ 8 * (n + 1)) (separate i (by omega) j)
    have earlier := ih (fun i h => readAligned i (by omega)) (fun i h => writeAligned i (by omega))
      (fun i h => read i (by omega)) (fun i h => write i (by omega)) separate'
    have shape := copy_prefix s src dst fromOff toOff loadBytes storeBytes n srcKept dstKept separate'
    simp only [copyPrefix, dataGrants_append]
    refine ⟨earlier, transfer_grants cur src dst _ _ _ _ dstKept ?_ ?_⟩
    · rw [shape.regs src srcKept]
      apply permit _ _ (readAligned n (by omega))
      rw [shape.memory]
      exact writeWords_canRead _ _ _ _ _ _ (read n (by omega))
    · rw [shape.regs dst dstKept]
      apply permit_write _ _ (writeAligned n (by omega))
      rw [shape.memory, writeWords_canWrite]
      exact write n (by omega)

end Crypto.X25519.Invert.RISCV64
