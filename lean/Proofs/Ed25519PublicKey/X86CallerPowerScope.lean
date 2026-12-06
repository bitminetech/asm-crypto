import Proofs.Ed25519PublicKey.X86CallerPowerFinish

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.ARM64.Imported (address_delta)

def powerOwnFloor (s : Cpu) : Val := s.regs.get .rsp - 200#64

private def scopedPowerAuth (auth : Authority) (s : Cpu) : Authority :=
  {auth with writable := fun p => auth.writable p ∧ ((p - powerOwnFloor s).toNat < 200 ∨
    (208 ≤ (p - powerOwnFloor s).toNat ∧ (p - powerOwnFloor s).toNat < 240))}

private theorem scopedPowerCode {s auth image base} (code : CodeAuthority image base auth) :
    CodeAuthority image base (scopedPowerAuth auth s) :=
  ⟨code.code, fun p x w => code.separate p x w.1⟩

private theorem ownPowerStackShift (s : Cpu) : callerStack s 72#64 = powerOwnFloor s + 80#64 := by
  simp only [callerStack, powerOwnFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem restrictedPowerCaller {windows root auth s} (mem : CallerPowerMemory windows root auth s) :
    CallerPowerMemory windows root (scopedPowerAuth auth s) s := by
  have loopBase : callerStack s 72#64 - 80#64 = powerOwnFloor s := by
    rw [ownPowerStackShift, BitVec.add_sub_cancel]
  have destination : s.regs.get .rdi = powerOwnFloor s + 208#64 := by
    rw [mem.target]
    simp only [powerOwnFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨⟨mem.entry.text, scopedPowerCode mem.entry.code, mem.entry.pc, mem.entry.live, ?_, mem.entry.source⟩,
    mem.field, scopedPowerCode mem.fieldCode, mem.loopRead, ?_, mem.readSaved, ?_, mem.target, mem.expRead,
    (fun j f w => mem.expReadonly j f w.1), mem.expWords, mem.inSavedApart, mem.inCopyApart, mem.link⟩
  · intro j fit
    have permit := mem.entry.writes j fit
    refine ⟨permit.1, permit.2, Or.inl ?_⟩
    rw [ownPowerStackShift, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 80 = 80#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have permit := mem.loopWrite j fit
    refine ⟨permit.1, permit.2, Or.inl ?_⟩
    rw [loopBase, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have permit := mem.out j fit
    refine ⟨permit.1, permit.2, Or.inr ?_⟩
    rw [destination, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 208 = 208#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem callerPower_keepsOutside {windows root auth s} (mem : CallerPowerMemory windows root auth s)
    (p : Val) (lower : 200 ≤ (p - powerOwnFloor s).toNat)
    (away : (p - powerOwnFloor s).toNat < 208 ∨ 240 ≤ (p - powerOwnFloor s).toNat) :
    (powerReturned (imageBase windows root .fieldPower) s).mem.read p = s.mem.read p := by
  have proof := callerPower_fromMemory (restrictedPowerCaller mem)
  obtain ⟨_, trace⟩ := proof.path
  exact trace.keepsReadOnly p (by intro write; rcases write.2 with below | inside <;> omega)

end Crypto.Ed25519.PublicKey.X86_64
