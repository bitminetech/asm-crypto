import Proofs.Ed25519FePow.X86FreshPrologue

namespace Crypto.Ed25519.FePow.X86_64

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (DataGrants DataPermitted data_grants_append execute_append)
open Crypto.X25519.Add.X86_64 (memoryWords)
open Crypto.X25519.Mul.X86_64 (writes writes_byteView)
open Crypto.X86_64 (byteView_read byteView_read64)
open Crypto.HMACSHA256.ARM64 (writeWords_word writeWords_outside)

def snapshotWord (i : Nat) :=
  transferWordFrom .rdi (BitVec.ofNat 64 (8*i)) (BitVec.ofNat 64 (8*i)) .rsp (if i = 0 then 3 else 4)
    (if i = 0 then 4 else 5)

def snapshotCode (n : Nat) := (List.range n).flatMap snapshotWord

def snapshot (s : Cpu) (n : Nat) := execute (snapshotCode n) s

def sourceWord (s : Cpu) (i : Nat) := s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i))

theorem writes_outside (m : Mem) (d : Val) (w : Nat → Val) (n : Nat) (p : Val)
    (outside : 8*n ≤ (p-d).toNat) : (writes m d w n).read p = m.read p := by
  rw [← byteView_read (writes m d w n), writes_byteView]
  rw [read8_of_cell p (writeWords_outside _ _ _ n p outside), byteView_read]

structure Copied {base : Val} (c : Call base) (s t : Cpu) (n : Nat) : Prop where
  grants : DataGrants c.auth (snapshotCode n) s
  pc : t.rip = s.rip + BitVec.ofNat 64 (if n = 0 then 0 else 9*n-2)
  live : t.ms = none
  registers : ∀ r : GPR, r ≠ .rax → t.regs.get r = s.regs.get r
  memory : t.mem = writes s.mem (s.regs.get .rsp) (sourceWord s) n

theorem snapshot_effect {base : Val} (c : Call base) (s : Cpu) (n : Nat) (bound : n ≤ 4)
    (stack : s.regs.get .rsp = localStack c.cpu) (input : s.regs.get .rdi = (inputArea c.cpu).base)
    (live : s.ms = none) :
    Copied c s (snapshot s n) n := by
  induction n with
  | zero => exact ⟨trivial, (BitVec.add_zero _).symm, live, fun _ _ => rfl, rfl⟩
  | succ n ih =>
    let p := snapshot s n
    have h := ih (by omega)
    have next : snapshotCode (n + 1) = snapshotCode n ++ snapshotWord n := by
      simp [snapshotCode, List.range_succ]
    have endStep : snapshot s (n + 1) = execute (snapshotWord n) p := by
      rw [snapshot, next, execute_append]
      rfl
    have sp : p.regs.get .rsp = s.regs.get .rsp := h.registers .rsp (by decide)
    have src : p.regs.get .rdi = s.regs.get .rdi := h.registers .rdi (by decide)
    have word : sourceWord p n = sourceWord s n := by
      unfold sourceWord
      rw [src, input]
      apply Mem.readN_congr _ _ _ 8
      intro j jfit
      rw [BitVec.add_assoc, ← BitVec.ofNat_add, h.memory]
      apply writes_outside
      have source := caller_region_contains_offset _ c.inputValid (8*n+j)
        (by change 8*n+j < 32; omega)
      rw [stack, localStack]
      have ready := outsideStackPart c _ (fun inside => c.stackInput _ ⟨inside, source⟩)
        80 (8*n) (by change 80 + 8*n ≤ 232; omega)
      exact ready
    have load : DataPermitted c.auth ⟨false, p.regs.get .rdi + BitVec.ofNat 64 (8*n), 8⟩ := by
      intro addr hit
      obtain ⟨j, fits, rfl⟩ := hit
      change j < 8 at fits
      rw [src, input, BitVec.add_assoc, ← BitVec.ofNat_add]
      have inside := caller_region_contains_offset _ c.inputValid (8*n+j)
        (by change 8*n+j < 32; omega)
      exact ⟨c.dataPC _ (.inl (.inr (.inr (.inr (.inl inside))))), c.inputRead _ inside⟩
    have store : DataPermitted c.auth ⟨true, p.regs.get .rsp + BitVec.ofNat 64 (8*n), 8⟩ := by
      rw [sp, stack, localStack, BitVec.add_assoc]
      change DataPermitted c.auth ⟨true, (stackArea c.cpu).base + (BitVec.ofNat 64 80 + BitVec.ofNat 64 (8*n)), 8⟩
      rw [← BitVec.ofNat_add]
      exact c.stackData true (80 + 8*n) 8 (by omega)
    have grants : DataGrants c.auth (snapshotCode (n + 1)) s := by
      rw [next, data_grants_append]
      exact ⟨h.grants, transfer_from_grants _ _ _ _ _ _ _ (by decide) h.live load store⟩
    have stepEq := transferWordFrom_effect p .rdi (BitVec.ofNat 64 (8*n)) (BitVec.ofNat 64 (8*n)) .rsp
      (if n = 0 then 3 else 4) (if n = 0 then 4 else 5) (by decide) h.live
    change execute (snapshotWord n) p = _ at stepEq
    rw [endStep, stepEq]
    refine ⟨grants, ?_, h.live, ?_, ?_⟩
    · rw [h.pc, BitVec.add_assoc, BitVec.add_assoc, ← BitVec.ofNat_add, ← BitVec.ofNat_add]
      congr 2
      by_cases z : n = 0 <;> simp [z] <;> congr 1 <;> omega
    · intro r untouched
      rw [Regs.get_set_ne _ _ _ _ (Ne.symm untouched)]
      exact h.registers r untouched
    · change p.mem.writeSize .q (p.regs.get .rsp + BitVec.ofNat 64 (8*n)) (sourceWord p n) = _
      rw [h.memory, sp, word, writes]
      simp [Nat.mul_comm]

theorem snapshot_value {base : Val} {c : Call base} {s t : Cpu} (copy : Copied c s t 4) :
    fieldAt t (t.regs.get .rsp) = fieldAt s (s.regs.get .rdi) := by
  have each (i : Fin 4) :
      t.mem.readSize .q (t.regs.get .rsp + BitVec.ofNat 64 (8*i.val)) = sourceWord s i.val := by
    rw [copy.registers .rsp (by decide), byteView_read64, copy.memory, writes_byteView]
    exact writeWords_word _ _ _ _ _ i.isLt (by decide)
  have a := each 0
  have b := each 1
  have c := each 2
  have d := each 3
  simp [fieldAt, memoryWords, sourceWord] at a b c d ⊢
  rw [a, b, c, d]

theorem snapshot_observed {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 20#64) (text : Crypto.Poly1305.X86_64.loaded instructions base s)
    (copy : Copied c s (snapshot s 4) 4) :
    LinkedReplay base c.auth s (Crypto.X25519.Mul.X86_64.publicEvents (snapshotCode 4) s) (snapshot s 4) :=
  fragment_observed (off := 20) (ops := snapshotCode 4) (by decide +kernel) pc text c.wrapperCode copy.grants copy.live

theorem snapshot_path {base : Val} (c : Call base) (s : Cpu)
    (pc : s.rip = base + 20#64) (text : Crypto.Poly1305.X86_64.loaded instructions base s)
    (copy : Copied c s (snapshot s 4) 4) : Path base c.auth s (snapshot s 4) :=
  ⟨_, snapshot_observed c s pc text copy⟩

theorem snapshot_events_eq {s t : Cpu} (same : SameTransferState .rdi .rsp s t) :
    Crypto.X25519.Mul.X86_64.publicEvents (snapshotCode 4) s =
      Crypto.X25519.Mul.X86_64.publicEvents (snapshotCode 4) t :=
  (transfers_paired same (List.range 4) (fun i => 8*i) (fun i => 8*i)
    (fun i => if i = 0 then 3 else 4) (fun i => if i = 0 then 4 else 5) (by decide) (by decide)).1

end Crypto.Ed25519.FePow.X86_64
