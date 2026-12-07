import Proofs.Ed25519PublicKey.RISCV64SegmentFromText
import Proofs.Poly1305.RISCV64Replay

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.SHA512Block.RISCV64 (SegmentAccess)

structure CallerText (image : List (Array UInt8)) (address : Addr) (bytes : Nat) (s : CPU) : Prop where
  loaded : loaded image address s
  ram : RAMWindow address bytes
  exec : s.mem.canExec address bytes = true
  length : byteLength image ≤ bytes

theorem replay_keepsUnwritable {image : List (Array UInt8)} {base : Addr} {s out : CPU}
    {ops : List Op} {events : List (List Access)} (path : Replay image base s ops events out)
    (p : Addr) (held : ((s.mem.perm p).w && !(s.mem.perm p).x) = false) :
    out.mem.cells p = s.mem.cells p := by
  induction path with
  | nil => rfl
  | @step s out op tail es fetched granted rest ih =>
    have stable : (((op.step s).mem.perm p).w && !((op.step s).mem.perm p).x) = false := by
      rw [op.permissions]
      exact held
    exact (ih stable).trans (op.protected_cell s p granted held)

theorem CallerText.replay {image codeImage : List (Array UInt8)} {address pc : Addr} {bytes : Nat}
    {s t : CPU} {ops : List Op} {events : List (List Access)}
    (text : CallerText image address bytes s) (path : Replay codeImage pc s ops events t) :
    CallerText image address bytes t := by
  induction path with
  | nil => exact text
  | @step s out op tail trace _ granted _ ih =>
    apply ih
    have perm := Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm (op.permissions s)
    refine ⟨?_, text.ram, ?_, text.length⟩
    · intro j inside
      let p := address + BitVec.ofNat 64 j
      have executable := (allPerm_true_iff _ _ _ _).mp text.exec j (by
        exact Nat.lt_of_lt_of_le inside text.length)
      have immutable : ((s.mem.perm p).w && !(s.mem.perm p).x) = false := by
        change ((s.mem.perm (address + BitVec.ofNat 64 j)).w &&
          !(s.mem.perm (address + BitVec.ofNat 64 j)).x) = false
        simp [executable]
      change UInt8.ofBitVec ((op.step s).mem.read8 p) = _
      rw [read8_of_cell _ (op.protected_cell s p granted immutable)]
      exact text.loaded j inside
    · change (op.step s).mem.allPerm (·.x) address bytes = true
      rw [perm]
      exact text.exec

theorem CallerText.segment {image fragment : List (Array UInt8)} {base : Addr} {extent : Nat}
    {s out : CPU} {ops : List Op}
    (text : CallerText image base extent s) (segment : SegmentAccess fragment ops s out)
    (decode : checkFragment fragment 0 ops = true) (result : out = execute ops s) :
    CallerText image base extent out := by
  obtain ⟨_, ran⟩ := fragment_replay decode (by simp) segment.imageBytes segment.executable segment.grants
  exact result.symm ▸ text.replay ran

set_option maxRecDepth 8192 in
theorem forwardEven (p : Addr) (off : Nat) (even : p.toNat % 2 = 0) (delta : off % 2 = 0) :
    (p + BitVec.ofNat 64 off).toNat % 2 = 0 := by
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), Nat.add_mod, even, BitVec.toNat_ofNat,
    Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2 ^ 64), delta]

end Crypto.Ed25519.PublicKey.RISCV64
