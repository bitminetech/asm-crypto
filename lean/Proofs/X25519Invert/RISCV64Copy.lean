import Proofs.X25519Invert.RISCV64Boundary

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Reg Addr)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)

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

end Crypto.X25519.Invert.RISCV64
