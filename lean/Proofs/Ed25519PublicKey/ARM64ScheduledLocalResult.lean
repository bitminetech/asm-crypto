import Proofs.Ed25519PublicKey.ARM64LinkedScheduling
import Proofs.Ed25519PublicKey.ARM64PublicKeyLocalResult

namespace Crypto.Ed25519.PublicKey.ARM64

open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.HMACSHA256.ARM64 (ScopedPermissions read64_eq_of_cells)
open Crypto.X25519.Add.ARM64 (readWords)
open Crypto.Ed25519.PublicKey (callScope reference)
open Crypto.Reference.SHA512Block (Word)

def armProfile (windows : Bool) : LinkedProfile := if windows then .armWindows else .armUnix

def publicKeyScope (windows : Bool) (base : Word) (s : Arm64.State) : BorrowScope :=
  callScope (armProfile windows) base s.sp (s.readReg64 .x0) (s.readReg64 .x1)

private theorem resultByteHeld (windows : Bool) (base : Word) (s : Arm64.State) (i : Fin 32)
    (valid : (outputRegion (s.readReg64 .x1)).Valid) :
    (publicKeyScope windows base s).protected (s.readReg64 .x1 + BitVec.ofNat 64 i.val) := by
  apply Or.inr ∘ Or.inr
  change (outputRegion (s.readReg64 .x1)).Contains (s.readReg64 .x1 + BitVec.ofNat 64 i.val)
  exact caller_region_contains_offset _ valid i.val i.isLt

theorem output_agrees {windows base s t u} (valid : (outputRegion (s.readReg64 .x1)).Valid)
    (kept : SameCellsOn (publicKeyScope windows base s).protected t.mem u.mem) :
    fieldAt u (s.readReg64 .x1) = fieldAt t (s.readReg64 .x1) := by
  let dst := s.readReg64 .x1
  have word (off : Nat) (bound : off ≤ 24) :
      u.mem.read64 (dst + BitVec.ofNat 64 off) = t.mem.read64 (dst + BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact (kept _ (resultByteHeld windows base s ⟨off + j.val, by omega⟩ valid)).symm
  have a : u.mem.read64 dst = t.mem.read64 dst := by simpa using word 0 (by decide)
  have b : u.mem.read64 (dst + 8) = t.mem.read64 (dst + 8) := word 8 (by decide)
  have c : u.mem.read64 (dst + 16) = t.mem.read64 (dst + 16) := word 16 (by decide)
  have d : u.mem.read64 (dst + 24) = t.mem.read64 (dst + 24) := word 24 (by decide)
  change fieldAt u dst = fieldAt t dst
  unfold fieldAt readWords
  rw [a, b, c, d]

theorem abi_agrees {s t u : Arm64.State} (serial : PublicKeyABI s t)
    (states : CPUProjection t = CPUProjection u) : PublicKeyABI s u := by
  have registers (r : Arm64.Reg) : t.readReg64 r = u.readReg64 r := by
    simpa only [projection_read64] using congrArg (fun v => v.readReg64 r) states
  exact ⟨(congrArg Arm64.State.sp states).symm.trans serial.stack,
    (congrArg Arm64.State.pc states).symm.trans serial.link,
    fun i => (registers _).symm.trans (serial.regs i),
    (registers _).symm.trans serial.status,
    (congrArg Arm64.State.status states).symm.trans serial.live⟩

attribute [local irreducible] publicKeyReturned

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3500000 in
theorem publicKey_scheduledLocalResult {windows base s seed}
    (placement : PublicKeyPlacement windows base s) (data : PublicKeyReferencePlacement windows base s seed)
    (outValid : (outputRegion (s.readReg64 .x1)).Valid)
    (scope : ScopedPermissions (publicKeyScope windows base s) s.mem)
    (env : BorrowEnvironment (publicKeyScope windows base s) (fun _ => True)) :
    ∃ events out, LinkedReplay s events (publicKeyReturned windows base s) ∧
      LinkedSchedule env 0 s events out ∧
      fieldAt out (s.readReg64 .x1) = reference seed ∧ PublicKeyABI s out ∧
      ∀ e ∈ events, CallAccess (publicKeyScope windows base s) (observedAccessEvent e) := by
  obtain ⟨path, produces, returns⟩ := publicKey_localResult placement data
  obtain ⟨events, serial⟩ := path.linked
  obtain ⟨out, interleaves, states, cells⟩ := serial.scheduled env scope 0 s rfl (fun _ _ => rfl)
  exact ⟨events, out, serial, interleaves, (output_agrees outValid cells).trans produces, abi_agrees returns states,
    serial.borrowed_accesses scope⟩

end Crypto.Ed25519.PublicKey.ARM64
