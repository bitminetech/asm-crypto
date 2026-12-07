import Proofs.Ed25519PublicKey.X86CallerPublicRestore
import Proofs.Ed25519PublicKey.X86ReboundEncodeDispatch

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.HMACSHA256.X86_64 (savedBase savedOffset returnCode)
open Crypto.SHA512Block.X86_64
open Crypto.X86_64 (Event)
open Crypto.X86_64.FieldReplay (loaded)

private theorem rootReturnMarker (s : Cpu) (live : s.ms = none) :
    let ready := markPublicKeyResult s
    ready.mem = s.mem ∧ ready.regs.get .rsp = s.regs.get .rsp ∧ ready.ms = none := by
  unfold markPublicKeyResult
  rw [step_mov_reg_imm _ _ _ live]
  exact ⟨rfl, Regs.get_set_ne _ _ _ _ (by decide : GPR.rax ≠ .rsp), live⟩

theorem reboundRootSavedFrame {s encoded : Cpu} (initialLive : s.ms = none)
    (active : encoded.ms = none) (stack : encoded.regs.get .rsp = s.regs.get .rsp - 248#64)
    (frame : ∀ i : Fin 48, encoded.mem.read (savedBase s + BitVec.ofNat 64 i.val) =
      (publicSaved s).mem.read (savedBase s + BitVec.ofNat 64 i.val))
    (link : encoded.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp))
    (canonicalLink : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true) :
    PublicKeySavedFrame s (markPublicKeyResult encoded) := by
  let ready := markPublicKeyResult encoded
  have cursor := rootReturnMarker encoded active
  have mem : ready.mem = encoded.mem := cursor.1
  have sp : ready.regs.get .rsp = (publicSaved s).regs.get .rsp := by
    rw [show ready.regs.get .rsp = _ from cursor.2.1, stack,
      (publicKeySaved_effect s initialLive).2.2.1, Regs.get_set_same]
  have retained (i : Fin 6) : ready.mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) =
      (publicSaved s).mem.readSize .q (savedBase s + BitVec.ofNat 64 (savedOffset i)) := by
    rw [mem]
    apply Mem.readN_congr
    intro j fit
    change j < 8 at fit
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact frame ⟨savedOffset i + j, by unfold savedOffset; have := i.isLt; omega⟩
  have readyLink : ready.mem.readSize .q (s.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) :=
    (congrArg (fun m : Mem => m.readSize .q (s.regs.get .rsp)) mem).trans link
  have saved : PublicKeySavedFrame s ready := publicKeySavedFrame_of_preservation s ready initialLive cursor.2.2
    sp readyLink canonicalLink retained
  exact saved

theorem reboundRootRestore {windows base auth s encoded events}
    (entry : PublicKeyEntryMemory base auth s)
    (path : Replay windows base auth s events encoded)
    (pc : encoded.rip = base + 66#64) (live : encoded.ms = none)
    (canonical : X86.canonical (encoded.mem.readSize .q (encoded.regs.get .rsp + 200#64 + 48#64)) = true)
    (rights : ∀ j < 56, X86.canonical (encoded.regs.get .rsp + 200#64 + BitVec.ofNat 64 j) = true ∧
      auth.readable (encoded.regs.get .rsp + 200#64 + BitVec.ofNat 64 j))
    (frame : PublicKeySavedFrame s (markPublicKeyResult encoded)) :
    Replay windows base auth encoded (observeScalarCode publicKeyRestore encoded) (run publicKeyRestore encoded) ∧
      PublicKeyABI s (run publicKeyRestore encoded) ∧ (run publicKeyRestore encoded).mem = encoded.mem := by
  have text := path.keepsText entry.text entry.code
  have native := publicKeyRestore_fromMemory ⟨text, entry.code, pc, live, canonical, rights⟩
  exact ⟨rootScalar (scalarAccessTrace native), epilogueABI s encoded live frame⟩

end Crypto.Ed25519.PublicKey.X86_64.Rebound
