import Proofs.X25519Invert.RISCV64Return

namespace Crypto.X25519.Invert.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.ARM64.Imported (canRead_write64 canWrite_write64)
open Crypto.HMACSHA256.ARM64 (writeWords_canRead writeWords_canWrite)

private theorem execute_append (a b : List Op) (s : CPU) : execute (a ++ b) s = execute b (execute a s) := by
  simp only [execute, List.foldl_append]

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

private theorem save_slot_effect (s : CPU) (i : Nat) (r : Reg) :
    (saveRegister i r).step s =
      (s.write (s.mem.write64 (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) (s.reg r))).advance 2 := by
  rfl

private theorem save_slots (s : CPU) (slots : List (Reg × Nat))
    (align : ∀ slot ∈ slots, (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * slot.2)).toNat % 8 = 0)
    (write : ∀ slot ∈ slots, s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * slot.2)) 8 = true) :
    DataGrants (slots.map fun (r, i) => saveRegister i r) s := by
  induction slots generalizing s with
  | nil => exact trivial
  | cons slot tail ih =>
    obtain ⟨r, i⟩ := slot
    simp only [List.map_cons, DataGrants]
    have a := align (r, i) List.mem_cons_self
    have w := write (r, i) List.mem_cons_self
    refine ⟨?_, ih _ ?_ ?_⟩
    · change (Access.write (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * i)) .double).permitted s.mem && true = true
      simp only [Access.permitted, Crypto.RISCV64.Width.bytes, a, w, beq_self_eq_true, Bool.and_true, decide_true]
    · intro slot hs
      exact align slot (List.mem_cons_of_mem _ hs)
    · intro slot hs
      have before := write slot (List.mem_cons_of_mem _ hs)
      rw [save_slot_effect]
      change (s.mem.write64 _ _).canWrite (s.reg 2#5 + BitVec.ofNat 64 (64 + 8 * slot.2)) 8 = true
      rwa [canWrite_write64]

theorem save_grants (s : CPU)
    (align : ∀ i < 13, ((s.reg 2#5 - 176#64) + BitVec.ofNat 64 (64 + 8 * i)).toNat % 8 = 0)
    (write : ∀ i < 13, s.mem.canWrite ((s.reg 2#5 - 176#64) + BitVec.ofNat 64 (64 + 8 * i)) 8 = true) :
    DataGrants save s := by
  have range (slot : Reg × Nat) (member : slot ∈ savedRegs.zipIdx) : slot.2 < 13 := by
    have positions : savedRegs.zipIdx.map Prod.snd = List.range 13 := by decide +kernel
    have inside := List.mem_map_of_mem (f := Prod.snd) member
    rwa [positions, List.mem_range] at inside
  have sp : (reserveFrame.step s).reg 2#5 = s.reg 2#5 - 176#64 := by
    change ((s.advance 2).put 2#5 (s.reg 2#5 + (-176#64))).reg 2#5 = _
    simp [Crypto.RISCV64.reg_put, BitVec.sub_eq_add_neg]
  change _ ∧ DataGrants _ (reserveFrame.step s)
  exact ⟨rfl, save_slots _ _ (fun slot member => by rw [sp]; exact align _ (range slot member))
    (fun slot member => by rw [sp]; exact write _ (range slot member))⟩

set_option maxRecDepth 8192 in
theorem accumulator_grants (s : CPU)
    (alignment : ∀ i < 4, (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)).toNat % 8 = 0)
    (writable : ∀ i < 4, s.mem.canWrite (s.reg 2#5 + BitVec.ofNat 64 (32 + 8 * i)) 8 = true) :
    DataGrants setAccumulator s := by
  have p0 := alignment 0 (by decide)
  have p1 := alignment 1 (by decide)
  have p2 := alignment 2 (by decide)
  have p3 := alignment 3 (by decide)
  have h0 := writable 0 (by decide)
  have h1 := writable 1 (by decide)
  have h2 := writable 2 (by decide)
  have h3 := writable 3 (by decide)
  change (s.reg 2#5 + 32#64).toNat % 8 = 0 at p0
  change (s.reg 2#5 + 40#64).toNat % 8 = 0 at p1
  change (s.reg 2#5 + 48#64).toNat % 8 = 0 at p2
  change (s.reg 2#5 + 56#64).toNat % 8 = 0 at p3
  change s.mem.canWrite (s.reg 2#5 + 32#64) 8 = true at h0
  change s.mem.canWrite (s.reg 2#5 + 40#64) 8 = true at h1
  change s.mem.canWrite (s.reg 2#5 + 48#64) 8 = true at h2
  change s.mem.canWrite (s.reg 2#5 + 56#64) 8 = true at h3
  simp (config := {decide := true}) [CPU.reg] at p0 p1 p2 p3 h0 h1 h2 h3
  simp (config := {decide := true}) [setAccumulator, DataGrants, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.store, Op.accesses, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Access.permitted, Crypto.RISCV64.Width.bytes, CPU.write, CPU.advance, CPU.put, CPU.reg,
    canWrite_write64, p0, p1, p2, p3, h0, h1, h2, h3]

set_option maxRecDepth 8192 in
theorem restore_grants (s : CPU)
    (align : ∀ i < 13, (savedAddress s i).toNat % 8 = 0)
    (read : ∀ i < 13, s.mem.canRead (savedAddress s i) 8 = true) : DataGrants restore s := by
  have facts (i : Fin 13) : (savedAddress s i.val).toNat % 8 = 0 ∧ s.mem.canRead (savedAddress s i.val) 8 = true :=
    ⟨align _ i.isLt, read _ i.isLt⟩
  have a := facts 0; have b := facts 1; have c := facts 2; have d := facts 3
  have e := facts 4; have f := facts 5; have g := facts 6; have h := facts 7
  have i := facts 8; have j := facts 9; have k := facts 10; have l := facts 11; have m := facts 12
  simp (config := {decide := true}) [savedAddress, CPU.reg] at a b c d e f g h i j k l m
  simp (config := {decide := true}) [restore, savedRegs, restoreRegister, DataGrants, scalar, Op.step,
    Crypto.AES128CTR.RISCV64.Op.step, Crypto.Poly1305.RISCV64.scalar, Crypto.Poly1305.RISCV64.Op.step,
    Crypto.ChaCha20.RISCV64.Op.step, Crypto.HMACSHA256.RISCV64.Op.step, Crypto.RISCV64.Instruction.step,
    Crypto.RISCV64.Width.load, Op.accesses, Crypto.AES128CTR.RISCV64.Op.accesses, Crypto.Poly1305.RISCV64.Op.accesses,
    Crypto.ChaCha20.RISCV64.Op.accesses, Crypto.HMACSHA256.RISCV64.Op.accesses, Crypto.RISCV64.Instruction.observations, Crypto.RISCV64.Op.accesses,
    Access.permitted, Crypto.RISCV64.Width.bytes, CPU.put, CPU.advance, CPU.reg,
    a.1, a.2, b.1, b.2, c.1, c.2, d.1, d.2, e.1, e.2, f.1, f.2, g.1, g.2,
    h.1, h.2, i.1, i.2, j.1, j.2, k.1, k.2, l.1, l.2, m.1, m.2]

end Crypto.X25519.Invert.RISCV64
