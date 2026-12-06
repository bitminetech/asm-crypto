import Proofs.Ed25519ScalarReduce.X86Start
import Proofs.Ed25519PublicKey.X86PointSnapshotTrace

namespace Crypto.Ed25519.ScalarReduce.X86_64

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (callerEnter execute_append)
open Crypto.Ed25519.PublicKey.X86_64
  (snapshotWords snapshotWords_word snapshotSourceWord SnapshotSourceDisjoint snapshotWords_keepsRegister)
open Crypto.HMACSHA256.X86_64 (enteredFrame frame_saved_memory frame_saved_outside savedBase)

theorem same_snapshot_instructions : snapshots = snapshotWords .rdi 0 8 := by decide +kernel

def afterSnapshots (s : Cpu) := run snapshots (captured s)

theorem exact_setup_effect (s : Cpu) (live : s.ms = none) :
    execute setup s = afterSnapshots s := by
  rw [setup_shape, execute_append, capture_prefix s live]
  rfl

theorem snapshot_preserves (s : Cpu) (register : GPR) (live : s.ms = none)
    (other : register ≠ .rax) :
    (afterSnapshots s).regs.get register = (captured s).regs.get register ∧
      (afterSnapshots s).ms = none := by
  change (run snapshots (captured s)).regs.get register = _ ∧ (run snapshots (captured s)).ms = none
  rw [same_snapshot_instructions]
  have capturedLive := (captured_fields s.rip s live rfl).alive
  exact snapshotWords_keepsRegister (captured s) .rdi 0 capturedLive register other 8

theorem copied_word {base : Val} (s : Cpu) (state : Captured base s (captured s))
    (apart : SnapshotSourceDisjoint (captured s) .rdi 0 8) (i : Fin 8) :
    (afterSnapshots s).mem.readSize .q (s.regs.get .rsp - 184 + BitVec.ofNat 64 (8 * i.val)) =
      (captured s).mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
  change (run snapshots (captured s)).mem.readSize .q _ = _
  have copied := snapshotWords_word (captured s) .rdi 0 8 state.alive (by decide) apart (by decide) i
  rw [← same_snapshot_instructions, snapshotSourceWord, state.stack, state.input] at copied
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using copied

theorem captured_outside_frame {base : Val} (s : Cpu) (state : Captured base s (captured s))
    (p : Val) (apart : 48 ≤ (p - savedBase s).toNat) :
    (captured s).mem.read p = s.mem.read p := by
  rw [state.memory, ← frame_saved_memory .entry]
  exact frame_saved_outside .entry s p apart

theorem copied_original {base : Val} (s : Cpu) (state : Captured base s (captured s))
    (apart : SnapshotSourceDisjoint (captured s) .rdi 0 8)
    (inputAway : ∀ (i : Fin 8) (j : Fin 8), 48 ≤
      ((s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val) + BitVec.ofNat 64 j.val) - savedBase s).toNat)
    (i : Fin 8) :
    (afterSnapshots s).mem.readSize .q (s.regs.get .rsp - 184 + BitVec.ofNat 64 (8 * i.val)) =
      s.mem.readSize .q (s.regs.get .rdi + BitVec.ofNat 64 (8 * i.val)) := by
  rw [copied_word s state apart i]
  apply Mem.readN_congr
  intro j bound
  exact captured_outside_frame s state _ (inputAway i ⟨j, bound⟩)

end Crypto.Ed25519.ScalarReduce.X86_64
