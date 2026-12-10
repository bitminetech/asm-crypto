import Proofs.BlsFpPow.X86StandardChildAuthority
import Proofs.X86_64.Memory64

namespace Crypto.BlsFpPow.X86_64.Standard

open Crypto.BlsFpPow.X86_64 (localStack)

open X86 Crypto.Baseline
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X86_64 (Event read64_write64)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Keccak256 (byteLength)

theorem nested_return (accelerated : Bool) (base : Val) (site : Site) (s : Cpu) :
    let t := entryState accelerated base site s
    t.mem.readSize .q (t.regs.get .rsp) = returnAddress base site := by
  simp only [entryState, Regs.get_set_same]
  exact read64_write64 _ _ _

theorem resume_bounds (accelerated : Bool) : ∀ site : Site, siteOffset site + 5 < byteLength (instructions accelerated) := by
  cases accelerated <;> decide +kernel

theorem return_canonical {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (site : Site) : canonical (returnAddress base site) = true := by
  unfold returnAddress callAddress
  rw [BitVec.add_assoc, ← show BitVec.ofNat 64 5 = 5#64 from rfl, ← BitVec.ofNat_add]
  exact (c.wrapperRights.code _ (resume_bounds accelerated site)).1

theorem child_register (accelerated : Bool) (base : Val) (site : Site) (s : Cpu) (reg : GPR) (different : reg ≠ .rsp) :
    (entryState accelerated base site s).regs.get reg = s.regs.get reg := by
  simp [entryState, Regs.get_set_ne, Ne.symm different]

theorem nested_aligned {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (site : Site) {s : Cpu}
    (stack : s.regs.get .rsp = localStack c.cpu) :
    ((entryState accelerated base site s).regs.get .rsp).toNat % 16 = 8 := by
  rw [(call_restores_address accelerated site base s).2, innerStack, stack]
  change (c.cpu.regs.get .rsp - 48#64 - 824#64 - 8#64).toNat % 16 = 8
  rw [BitVec.sub_sub, BitVec.sub_sub]
  change (c.cpu.regs.get .rsp - 880#64).toNat % 16 = 8
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, c.stackAligned]
  decide

theorem slot_aligned {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i : Slot) : (slot c.cpu i).base.toNat % 8 = 0 := by
  rw [slot_address]
  change ((c.cpu.regs.get .rsp - 48#64 - 824#64) + BitVec.ofNat 64 (48 * i.val)).toNat % 8 = 0
  rw [BitVec.sub_sub]
  change ((c.cpu.regs.get .rsp - 872#64) + BitVec.ofNat 64 (48 * i.val)).toNat % 8 = 0
  have aligned : (c.cpu.regs.get .rsp - 872#64).toNat % 8 = 0 := by
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod,
      ← Nat.mod_mod_of_dvd (c.cpu.regs.get .rsp).toNat (by decide : 8 ∣ 16), c.stackAligned]
    decide
  rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, aligned,
    BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
  omega

theorem slots_disjoint {accelerated : Bool} {base : Val} (c : Invocation accelerated base) (i j : Slot)
    (different : i ≠ j) : (slot c.cpu i).Disjoint (slot c.cpu j) := by
  rcases lt_trichotomy i.val j.val with first | equal | second
  · exact slot_separate c i j first
  · exact False.elim (different (Fin.ext equal))
  · exact fun p both => slot_separate c j i second p ⟨both.2, both.1⟩

end Crypto.BlsFpPow.X86_64.Standard
