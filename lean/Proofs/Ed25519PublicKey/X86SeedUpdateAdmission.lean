import Proofs.Ed25519PublicKey.X86SeedWrapperUpdateCall

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.X86_64.FieldReplay (loaded)

structure SHAUpdateSaveMemory (base : Val) (auth : Authority) (s : Cpu) : Prop where
  pc : s.rip = base
  live : s.ms = none
  text : loaded updateImage base s
  code : CodeAuthority updateImage base auth
  stack : ∀ j < 48, canonical ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j) = true ∧
    auth.writable ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j)

private theorem pushAddress (sp : Val) (n : Nat) (within : n ≤ 48) :
    sp - BitVec.ofNat 64 n = (sp - 48#64) + BitVec.ofNat 64 (48 - n) := by
  rw [← BitVec.ofNat_sub_ofNat_of_le _ _ (by omega) within]
  calc
    sp - BitVec.ofNat 64 n = sp + (-BitVec.ofNat 64 n) := BitVec.sub_eq_add_neg _ _
    _ = (sp - 48#64 + 48#64) + (-BitVec.ofNat 64 n) := by rw [BitVec.sub_add_cancel]
    _ = (sp - 48#64) + (48#64 - BitVec.ofNat 64 n) := by rw [BitVec.add_assoc, ← BitVec.sub_eq_add_neg]

theorem shaFrameSave_grants {s : Cpu} {auth : Authority} (live : s.ms = none)
    (stack : ∀ j < 48, canonical ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j) = true ∧
      auth.writable ((s.regs.get .rsp - 48#64) + BitVec.ofNat 64 j)) :
    observedDataGrants auth updateSaveCode s := by
  apply callerEnter_granted 8#64 4 live
  intro i hi p ⟨j, hj, addr⟩
  subst p
  change j < 8 at hj
  change canonical (s.regs.get .rsp - BitVec.ofNat 64 (8 * (i + 1)) + BitVec.ofNat 64 j) = true ∧ _
  rw [pushAddress _ _ (by omega), BitVec.add_assoc, ← BitVec.ofNat_add]
  exact stack _ (by omega)

set_option maxRecDepth 8192 in
theorem seedUpdate_saveFromMemory {base auth s} (entry : SHAUpdateSaveMemory base auth s) :
    UpdateAccess base auth s updateSaveCode := by
  have saved := Crypto.Poly1305.X86_64.caller_enter_execution s 8#64 4 entry.live
  have state := Crypto.Poly1305.X86_64.entered_caller_state s 8#64 4
  have ok : (run updateSaveCode s).ms = none := by
    rw [show run updateSaveCode s = _ from saved, state.1]
    exact entry.live
  have grants := shaFrameSave_grants entry.live entry.stack
  exact fragmentPlacement_fromText (off := 0) (by decide +kernel) (by simpa using entry.pc) entry.text entry.code grants ok

end Crypto.Ed25519.PublicKey.X86_64
