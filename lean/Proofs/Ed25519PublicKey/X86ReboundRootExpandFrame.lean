import Proofs.Ed25519PublicKey.X86ReboundEntry
import Proofs.Ed25519PublicKey.X86ReboundExpandMatched

namespace Crypto.Ed25519.PublicKey.X86_64.Rebound

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (seedCall)
open Crypto.HMACSHA256.X86_64 (savedBase store64_outside)
open Crypto.ARM64.Imported (address_delta)

private theorem topExpandArgs_control (s : Cpu) (live : s.ms = none) :
    let ready := run publicKeyExpandArgs s
    ready.mem = s.mem ∧ ready.regs.get .rsp = s.regs.get .rsp := by
  let a := step (Crypto.Poly1305.X86_64.move .rbx .rsi) s
  let b := step (Crypto.Poly1305.X86_64.move .rsi .rdi) a
  have first := Crypto.Poly1305.X86_64.move_effect s .rbx .rsi live
  have alive : a.ms = none := (congrArg Cpu.ms first).trans live
  have next := Crypto.Poly1305.X86_64.move_effect a .rsi .rdi alive
  have start : b.ms = none := (congrArg Cpu.ms next).trans alive
  change let ready := step ⟨.lea .q .rdi {base := some .rsp}, 4⟩ b
    ready.mem = _ ∧ ready.regs.get .rsp = _
  rw [step_lea .q .rdi _ start rfl, show b = _ from next, show a = _ from first]
  simp (config := {decide := true}) [Regs.get_set_ne]

set_option maxRecDepth 8192 in
private theorem rootExpandEntry_keepsSave {base auth root} (entry : PublicKeyEntryMemory base auth root)
    (i : Fin 48) :
    (publicExpandEntry root).mem.read (savedBase root + BitVec.ofNat 64 i.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 i.val) := by
  let ready := publicExpandReady root
  have opened := publicKeySaved_effect root entry.live
  have setup := topExpandArgs_control (publicSaved root) opened.1
  have call := publicKeyExpandCall_fromEntry entry
  have values := call_operands ready publicExpandDisplacement call.live call.canonical
  change (step (seedCall publicExpandDisplacement) ready).mem.read _ = _
  rw [values.2.2.2.2.2, show ready.mem = _ from setup.1, show ready.regs.get .rsp = _ from setup.2,
    opened.2.2.1, Regs.get_set_same, BitVec.sub_sub]
  apply Crypto.HMACSHA256.X86_64.store64_outside
  have address : savedBase root = root.regs.get .rsp - 256#64 + 208#64 := by
    simp only [savedBase, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  rw [show 248#64 + 8#64 = 256#64 from rfl, address, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 208 = 208#64 from rfl,
    ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by have := i.isLt; omega)]
  omega


private theorem noOverlap {p : Val} {r : Region}
    (far : r.bytes ≤ (p - r.base).toNat) : ¬r.Contains p := by
  intro hit
  unfold Region.Contains at hit
  rw [BitVec.toNat_sub_of_le hit.1] at far
  omega

private theorem slotDist (s : Val) (off : Val) (j : Fin 48) :
    ((s - 48#64 + BitVec.ofNat 64 j.val) - (s - off)).toNat =
      (off - 48#64 + BitVec.ofNat 64 j.val).toNat := by
  apply congrArg BitVec.toNat
  apply BitVec.sub_eq_iff_eq_add.mpr
  rw [BitVec.sub_eq_add_neg s 48#64, BitVec.sub_eq_add_neg off 48#64]
  calc
    s + -48#64 + BitVec.ofNat 64 j.val =
        (off + (-48#64 + BitVec.ofNat 64 j.val)) + (s - off) := by
      have z : off + (s - off) = s := by rw [BitVec.add_comm, BitVec.sub_add_cancel]
      calc
        s + -48#64 + BitVec.ofNat 64 j.val = (off + (s - off)) + (-48#64 + BitVec.ofNat 64 j.val) := by
          rw [z, BitVec.add_assoc]
        _ = _ := by ac_rfl
    _ = _ := by simp only [BitVec.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
theorem reboundExpand_keepsRootSave {windows base auth root out seed}
    (entry : PublicKeyEntryMemory base auth root)
    (a : ExpandAdmission windows base auth (publicExpandEntry root) seed)
    (result : Expanded a out) (j : Fin 48) :
    out.mem.read (savedBase root + BitVec.ofNat 64 j.val) =
      (publicSaved root).mem.read (savedBase root + BitVec.ofNat 64 j.val) := by
  let before := publicExpandEntry root
  let child := expandSHAEntry windows before
  let sp := root.regs.get .rsp
  let p := savedBase root + BitVec.ofNat 64 j.val
  let k : Fin 304 := ⟨256 + j.val, by have := j.isLt; omega⟩
  have expanded := publicKeyExpandEntry_fromMemory entry
  have h := expandHashEntry_data (expandPrefix_fromMemory a.entry) a.ready
  have parent : before.regs.get .rsp = sp - 256#64 := expanded.stack
  have place : savedBase before + BitVec.ofNat 64 k.val = p := by
    change before.regs.get .rsp - 48#64 + BitVec.ofNat 64 (256+j.val) = _
    rw [parent, BitVec.sub_sub, BitVec.ofNat_add, ← BitVec.add_assoc]
    change sp - (256#64 + 48#64) + 256#64 + BitVec.ofNat 64 j.val =
      sp - 48#64 + BitVec.ofNat 64 j.val
    rw [BitVec.add_comm (256#64), ← BitVec.sub_sub, BitVec.sub_add_cancel]
  have dst : before.regs.get .rdi = sp - 248#64 := expanded.scalar
  have output : child.regs.get .rsi = sp - 248#64 := h.output.trans dst
  have childFrame : child.regs.get .rsp - 1032#64 = sp - 1416#64 := by
    rw [show child.regs.get .rsp = _ from h.stack, parent, BitVec.sub_sub, BitVec.sub_sub]
    rfl
  have digest : 64 ≤ (p - (sp - 248#64)).toNat := by
    rw [show p = sp - 48#64 + BitVec.ofNat 64 j.val from rfl, slotDist]
    exact (show ∀ k : Fin 48, 64 ≤ (248#64 - 48#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
  have localFrame : 1032 ≤ (p - (sp - 1416#64)).toNat := by
    rw [show p = sp - 48#64 + BitVec.ofNat 64 j.val from rfl, slotDist]
    exact (show ∀ k : Fin 48, 1032 ≤ (1416#64 - 48#64 + BitVec.ofNat 64 k.val).toNat by decide +kernel) j
  have nonwritable : ¬ (Crypto.SHA512Blocks.X86_64.Caller.callScope
      (imageBase windows base .sha512) child 56).exclusive (savedBase before + BitVec.ofNat 64 k.val) := by
    rw [place]
    intro hit
    change (⟨child.regs.get .rsi, 64⟩ : Region).Contains p ∨
      (⟨child.regs.get .rsp - 1032#64, 1032⟩ : Region).Contains p at hit
    rw [output, childFrame] at hit
    exact hit.elim (noOverlap digest) (noOverlap localFrame)
  have gap : 32 ≤ (savedBase before + BitVec.ofNat 64 k.val - before.regs.get .rdi).toNat := by
    rw [place, dst]; exact (by decide : 32 ≤ 64).trans digest
  have bytes := result.frame k (by change 48 ≤ 256+j.val; omega) nonwritable gap
  rw [place] at bytes
  exact bytes.trans (rootExpandEntry_keepsSave entry j)

end Crypto.Ed25519.PublicKey.X86_64.Rebound
