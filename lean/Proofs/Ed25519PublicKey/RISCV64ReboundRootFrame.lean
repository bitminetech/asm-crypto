import Proofs.Ed25519PublicKey.RISCV64ReboundCallerSeed
import Proofs.Ed25519PublicKey.RISCV64ReboundCallerPrefix
import Proofs.Ed25519PublicKey.RISCV64ReboundRootPhase

namespace Crypto.Ed25519.PublicKey.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Poly1305.RISCV64
open Crypto.SHA512Block.RISCV64 (wordOffset)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (read8_of_cell address_delta)

private theorem rootFrameExpandBounds (sp : Addr) (i : Fin 13) (j : Fin 8) :
    let p := sp + 192#64 + wordOffset i.val + BitVec.ofNat 64 j.val
    24 ≤ (p - (sp - 176#64)).toNat ∧
    32 ≤ (p - (sp - 176#64 + 24#64)).toNat ∧
    1184 ≤ (p - (sp - 176#64 - 1184#64)).toNat ∧
    64 ≤ (p - sp).toNat ∧ p ≠ sp ∧ p ≠ sp + 31#64 ∧ 104 ≤ (p - (sp - 112#64)).toNat := by
  let off := 192#64 + wordOffset i.val + BitVec.ofNat 64 j.val
  have address : sp + 192#64 + wordOffset i.val + BitVec.ofNat 64 j.val = sp + off := by simp only [off, BitVec.add_assoc]
  have cancel (n : Addr) : sp + off - (sp + n) = off - n := by
    apply BitVec.sub_eq_iff_eq_add.mpr
    calc
      sp + off = ((off - n) + n) + sp := by rw [BitVec.sub_add_cancel]; ac_rfl
      _ = _ := by ac_rfl
  have facts : ∀ (i : Fin 13) (j : Fin 8),
      let d := 192#64 + wordOffset i.val + BitVec.ofNat 64 j.val
      24 ≤ (d - (-176#64)).toNat ∧ 32 ≤ (d - (-152#64)).toNat ∧
      1184 ≤ (d - (-1360#64)).toNat ∧ 64 ≤ d.toNat ∧ d ≠ 0#64 ∧ d ≠ 31#64 ∧
      104 ≤ (d - (-112#64)).toNat := by decide +kernel
  obtain ⟨h, c, f, dg, low, high, stores⟩ := facts i j
  dsimp only
  rw [address]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc
      24 ≤ (off - (-176#64)).toNat := h
      _ = _ := by rw [← cancel, ← BitVec.sub_eq_add_neg]
  · have origin : sp - 176#64 + 24#64 = sp + (-152#64) := by
      simp only [BitVec.sub_eq_add_neg, BitVec.add_assoc]; rfl
    rw [origin, cancel]; exact c
  · have origin : sp - 176#64 - 1184#64 = sp + (-1360#64) := by
      rw [BitVec.sub_sub, BitVec.sub_eq_add_neg]; rfl
    rw [origin, cancel]; exact f
  · rw [address_delta]; exact dg
  · intro eq
    have no : sp + off - sp = 0#64 := (congrArg (· - sp) eq).trans (BitVec.sub_self sp)
    rw [address_delta] at no
    exact low no
  · intro eq
    have no : sp + off - sp = 31#64 := (congrArg (· - sp) eq).trans (address_delta sp _)
    rw [address_delta] at no
    exact high no
  · calc
      104 ≤ (off - (-112#64)).toNat := stores
      _ = _ := by rw [← cancel, ← BitVec.sub_eq_add_neg]

private theorem rootFrameExpandAddress (s : CPU) :
    savedBase s = (publicKeyExpandEntry s).reg 2#5 + 192#64 := by
  rw [reboundExpandEntry_stack, savedBase, reservedStack]
  change s.reg 2#5 - 112#64 = s.reg 2#5 - (112#64 + 192#64) + 192#64
  rw [← BitVec.sub_sub, BitVec.sub_add_cancel]

theorem reboundExpansion_keepsRootByte {s expanded : CPU} {seed : Vector UInt8 32}
    (execution : FullExpansionResult (publicKeyExpandEntry s) expanded seed)
    (i : Fin 13) (j : Fin 8) :
    let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
    expanded.mem.read8 p = (publicKeySaved s).mem.read8 p := by
  let u := publicKeyExpandEntry s
  let p := savedBase s + wordOffset i.val + BitVec.ofNat 64 j.val
  have pos : p = u.reg 2#5 + 192#64 + wordOffset i.val + BitVec.ofNat 64 j.val :=
    congrArg (fun x => x + wordOffset i.val + BitVec.ofNat 64 j.val) (rootFrameExpandAddress s)
  have bounds := rootFrameExpandBounds (u.reg 2#5) i j
  have keep := execution.frame p
    (pos.symm ▸ bounds.1) (pos.symm ▸ bounds.2.1) (pos.symm ▸ bounds.2.2.1)
    (pos.symm ▸ bounds.2.2.2.1) (pos.symm ▸ bounds.2.2.2.2.1)
    (pos.symm ▸ bounds.2.2.2.2.2.1) (pos.symm ▸ bounds.2.2.2.2.2.2)
  exact keep.trans (congrArg (fun (m : Arm64.Memory) => m.read8 p) (reboundExpandCall_keepsMemory (publicKeySaved s)))

end Crypto.Ed25519.PublicKey.RISCV64
