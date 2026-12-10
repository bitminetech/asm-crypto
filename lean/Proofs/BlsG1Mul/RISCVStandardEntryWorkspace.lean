import Proofs.BlsG1Mul.RISCVStandardCaptureReady

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU Access)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256.RISCV64 (allPerm_eq_of_perm)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure EntryStackRights (s : CPU) : Prop where
  valid : (entryStack s).Valid
  readable : ∀ p, (entryStack s).Contains p → s.mem.canRead p 1 = true
  writable : ∀ p, (entryStack s).Contains p → s.mem.canWrite p 1 = true

theorem captured_workspace (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (rights : EntryStackRights s) :
    WorkspaceRights (captured s) := by
  have shape := core_slice s (captured s) stack
  have valid : (activeStack (captured s)).Valid := by
    rw [shape]
    exact slice_valid _ _ _ rights.valid (by change _ ≤ 2048; decide) (by decide)
  have inside (p) (hit : (activeStack (captured s)).Contains p) : (entryStack s).Contains p := by
    rw [shape] at hit
    exact slice_inside _ _ _ rights.valid (by change _ ≤ 2048; decide) (by decide) p hit
  refine ⟨valid, ?_, ?_⟩
  · intro p hit
    have allowed : (Access.read p .byte).permitted s.mem = true := by
      simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using rights.readable p (inside p hit)
    simpa [Access.permitted, Crypto.RISCV64.Width.bytes, Nat.mod_one] using path.keeps_access (.read p .byte) allowed
  · intro p hit
    simpa only [Arm64.Memory.canWrite, allPerm_eq_of_perm path.keeps_permissions] using rights.writable p (inside p hit)

theorem captured_stack_aligned (s : CPU)
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (aligned : (s.reg 2#5).toNat % 16 = 0) :
    ((captured s).reg 2#5).toNat % 16 = 0 := by
  rw [stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64),
    Nat.add_mod, aligned]
  decide

#print axioms captured_workspace
#print axioms captured_stack_aligned
end Crypto.BlsG1Mul.Standard.RISCV64
