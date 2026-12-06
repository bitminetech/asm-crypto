import Proofs.Ed25519PublicKey.RISCV64EntryAdmission

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.RISCV64.SailPort
open Crypto.Poly1305.RISCV64
open Crypto.ARM64.Imported (allPerm_true_iff read8_of_cell)
open Crypto.Keccak256 (byteLength)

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

theorem rootStub_replay (s : CPU) (call : PublicKeyEntryMemory s) :
    ∃ events, Replay publicKeyInstructions s.pc s (publicKeySaveCode ++ publicKeyExpandCall) events
      (publicKeyExpandEntry s) := by
  have save := publicKeySave_fromEntry s call
  have expand := publicKeyExpandCall_fromEntry s call
  have full : CodeGrants publicKeyInstructions s.pc s := by
    refine ⟨call.pcEven, ?_⟩
    apply (allPerm_true_iff _ _ _ _).mpr
    intro j inside
    have length : byteLength publicKeyInstructions ≤ 96 := by decide +kernel
    exact (allPerm_true_iff _ _ _ _).mp call.executable j (by omega)
  have right : DataGrants (publicKeySaveCode ++ publicKeyExpandCall) s := by
    apply (dataGrants_append _ _ _).mpr
    exact ⟨save.grants, expand.grants⟩
  have checked : checkFragment publicKeyInstructions 0 (publicKeySaveCode ++ publicKeyExpandCall) = true := by
    decide +kernel
  have trace := fragment_replay checked (by simp) call.text full right
  have same : execute (publicKeySaveCode ++ publicKeyExpandCall) s = publicKeyExpandEntry s := by
    rw [execute_append]
    rfl
  rwa [same] at trace

theorem callerText_atExpandEntry {image : List (Array UInt8)} {address : Addr} {bytes : Nat}
    {s : CPU} (caller : PublicKeyEntryMemory s) (text : CallerText image address bytes s) :
    CallerText image address bytes (publicKeyExpandEntry s) := by
  obtain ⟨_, path⟩ := rootStub_replay s caller
  exact text.replay path

end Crypto.Ed25519.PublicKey.RISCV64
