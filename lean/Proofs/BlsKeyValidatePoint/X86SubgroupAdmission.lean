import Proofs.BlsKeyValidatePoint.X86SubgroupEntry
import Proofs.BlsG1InSubgroup.X86Complete
import Proofs.BlsKeyValidatePoint.Reference

set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

namespace Crypto.BlsKeyValidatePoint.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsFp12Conjugate (slice slice_inside slice_valid slices_disjoint)
open Crypto.BlsG1InSubgroup.X86_64 hiding fullStack instructionBound
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsG1Double (readPoint pointRegion decode onCurve)

structure SubgroupStatic (adx : Bool) (base : Val) (rights : Authority) (s : Cpu) : Prop where
  image : ∀ i, loaded ((linkedFamily adx (subgroupBase base)).bytes i)
    ((linkedFamily adx (subgroupBase base)).address i) s
  valid : ∀ i, (imageRegion adx (subgroupBase base) i).Valid
  executable : ∀ p, codeAt adx (subgroupBase base) p → X86.canonical p = true ∧ rights.executable p
  literalRead : ∀ p, literalAt adx (subgroupBase base) p → X86.canonical p = true ∧ rights.readable p
  immutable : ∀ p, codeAt adx (subgroupBase base) p ∨ literalAt adx (subgroupBase base) p → ¬rights.writable p
  link : X86.canonical (CallSite.subgroup.link base) = true

private theorem subgroup_image {adx base rights s u es}
    (static : SubgroupStatic adx base rights s)
    (path : LinkedReplay (family adx base) rights s es u) :
    ∀ i, loaded ((linkedFamily adx (subgroupBase base)).bytes i)
      ((linkedFamily adx (subgroupBase base)).address i) u := by
  intro i j bound
  have hit := caller_region_contains_offset _ (static.valid i) j bound
  have frame := path.keeps_unwritable _ (static.immutable _ (.inl ⟨i, hit⟩))
  change UInt8.ofBitVec (u.mem.read ((imageRegion adx (subgroupBase base) i).base + BitVec.ofNat 64 j)) = _
  rw [frame]
  exact static.image i j bound

theorem subgroup_slots {base s prior u} (entry : SubgroupEntered base s prior u) :
    inputRegion u = slice (fullStack s) 2288 144 ∧ outputRegion u = slice (fullStack s) 2432 8 ∧
      ownedStack u = slice (fullStack s) 0 2280 := by
  obtain ⟨frame, _, _⟩ := stack_slices entry.stack
  refine ⟨?_, ?_, ?_⟩
  · unfold inputRegion pointRegion slice fullStack
    rw [entry.point]
    unfold pointSlot
    congr 1
    bv_omega
  · unfold outputRegion slice fullStack
    rw [entry.flag]
    unfold flagSlot
    congr 1
    bv_omega
  · simp [ownedStack, frame, slice, BitVec.add_zero]

def subgroup_invocation {adx base rights s prior u es}
    (res : WrapperResources adx base rights s) (static : SubgroupStatic adx base rights s)
    (aligned : (s.regs.get .rsp).toNat % 16 = 8)
    (path : LinkedReplay (family adx base) rights s es u) (entry : SubgroupEntered base s prior u)
    (validPoint : Crypto.BlsG1Neg.Valid (readPoint (byteView u.mem) (u.regs.get .rdi)))
    (curve : onCurve
      (decode (readPoint (byteView u.mem) (u.regs.get .rdi)))) :
    Invocation adx (subgroupBase base) := by
  have input := (subgroup_slots entry).1
  have output := (subgroup_slots entry).2.1
  have owned := (subgroup_slots entry).2.2
  have frame := (stack_slices entry.stack).1
  have work : workStack s = slice (fullStack s) 0 2504 := by simp [workStack, slice]
  have outOwned : outputRegion u = slice (workStack s) 2432 8 := by rw [output]; rfl
  have stackOwned : ownedStack u = slice (workStack s) 0 2280 := by rw [owned]; rfl
  have wrValid := writable_valid res.extent
  have outWrite p (h : (outputRegion u).Contains p) : X86.canonical p = true ∧ rights.writable p :=
    res.write p (slice_inside _ _ _ wrValid (by change _ ≤ 2504; decide) (by decide) p (outOwned ▸ h))
  have stackWrite p (h : (ownedStack u).Contains p) : X86.canonical p = true ∧ rights.writable p :=
    res.write p (slice_inside _ _ _ wrValid (by change _ ≤ 2504; decide) (by decide) p (stackOwned ▸ h))
  refine ⟨u, rights, entry.pc, entry.live, subgroup_image static path, static.valid, static.executable,
    static.literalRead, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, stackWrite, outWrite, ?_,
    validPoint, curve⟩
  · intro p image exclusive
    exact static.immutable p image (exclusive.elim (fun h => (outWrite p h).2) (fun h => (stackWrite p h).2))
  · rw [input]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  · rw [output]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  · rw [frame]
    exact slice_valid _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide)
  · rw [input, frame]
    intro p h
    exact slices_disjoint _ 0 2288 2288 144 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨h.2, h.1⟩
  · rw [output, frame]
    intro p h
    exact slices_disjoint _ 0 2288 2432 8 res.extent (by decide)
      (by change _ ≤ 2512; decide) (by decide) (by decide) p ⟨h.2, h.1⟩
  · rw [input, output]
    exact slices_disjoint _ _ _ _ _ res.extent (by decide : 2288 + 144 ≤ 2432)
      (by change _ ≤ 2512; decide) (by decide) (by decide)
  · rw [entry.stack, BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, aligned]
    decide
  · have mod8 : (s.regs.get .rsp).toNat % 8 = 0 := by omega
    rw [entry.point]
    unfold pointSlot
    change ((s.regs.get .rsp - 216#64).toNat % 8) = 0
    rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, mod8]
    decide
  · have mod8 : (s.regs.get .rsp).toNat % 8 = 0 := by omega
    rw [entry.flag]
    unfold flagSlot
    change ((s.regs.get .rsp - 216#64 + 144#64).toNat % 8) = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64), Nat.add_mod, BitVec.toNat_sub,
      Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64)]
    have fixed : (2^64 - (216#64).toNat + (s.regs.get .rsp).toNat) % 8 = 0 := by
      rw [Nat.add_mod, mod8]; decide
    rw [fixed]
    decide
  · intro p hit
    exact res.read p (slice_inside _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide) p (input ▸ hit))
  · intro p hit
    exact res.read p (slice_inside _ _ _ res.extent (by change _ ≤ 2512; decide) (by decide) p (frame ▸ hit))
  · rw [subgroup_link entry]
    exact static.link

end Crypto.BlsKeyValidatePoint.X86_64
