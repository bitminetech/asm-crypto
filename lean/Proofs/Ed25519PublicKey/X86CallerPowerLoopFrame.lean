import Proofs.Ed25519PublicKey.X86CallerPowerLoop

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.ARM64.Imported (address_delta)

private def powerRoundAuthority (a : Authority) (start : Cpu) : Authority :=
  {a with writable := fun p => a.writable p ∧ (p - (start.regs.get .rsp - 80#64)).toNat < 144}

private theorem restrictPowerCode {auth s image base} (source : CodeAuthority image base auth) :
    CodeAuthority image base (powerRoundAuthority auth s) :=
  ⟨source.code, fun p x w => source.separate p x w.1⟩

private theorem restrictPowerMemory {base auth s} (m : PowerMultiplyMemory base auth s) :
    PowerMultiplyMemory base (powerRoundAuthority auth s) s := by
  refine ⟨m.image, restrictPowerCode m.code, m.mul, restrictPowerCode m.mulCode,
    m.read, ?_, m.scratchRead, ?_⟩
  · intro j fit
    have permit := m.write j fit
    refine ⟨permit.1, permit.2, ?_⟩
    have position : s.regs.get .rsp + BitVec.ofNat 64 j =
        (s.regs.get .rsp - 80#64) + BitVec.ofNat 64 (80 + j) := by
      rw [BitVec.ofNat_add, ← BitVec.add_assoc, show BitVec.ofNat 64 80 = 80#64 from rfl, BitVec.sub_add_cancel]
    rw [position, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have permit := m.scratchWrite j fit
    refine ⟨permit.1, permit.2, ?_⟩
    rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem callerPowerLoop_keepsExterior {windows root auth s}
    (initial : PowerLoopStart (imageBase windows root .fieldPower) (powerEntered s))
    (memory : PowerMultiplyMemory (imageBase windows root .fieldPower) auth (powerEntered s))
    (table : PowerCallerExponent auth (powerEntered s)) (n : Nat) (fit : n ≤ 255) (p : Val)
    (outside : 144 ≤ (p - ((powerEntered s).regs.get .rsp - 80#64)).toNat) :
    (powerPrefix (imageBase windows root .fieldPower) s n).mem.read p = (powerEntered s).mem.read p := by
  have scope : PowerCallerExponent (powerRoundAuthority auth (powerEntered s)) (powerEntered s) :=
    ⟨table.readable, fun j fit w => table.readonly j fit w.1, table.words⟩
  have ran := callerPowerLoop_fromStart initial (restrictPowerMemory memory) scope n fit
  obtain ⟨_, trace⟩ := ran.path
  exact trace.keepsReadOnly p (fun w => (Nat.not_lt_of_ge outside) w.2)

end Crypto.Ed25519.PublicKey.X86_64
