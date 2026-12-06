import Proofs.Ed25519PublicKey.X86CallerEncodeEpilogue

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.ARM64.Imported (address_delta)

def encoderCallerFloor (s : Cpu) : Val := callerStack s 104#64 - 208#64

private def encoderCallerAuthority (auth : Authority) (s : Cpu) : Authority :=
  {auth with writable := fun p => auth.writable p ∧
    ((p - encoderCallerFloor s).toNat < 360 ∨ (p - s.regs.get .rdi).toNat < 32)}

private theorem encoderScopedCode {auth s base image} (code : CodeAuthority image base auth) :
    CodeAuthority image base (encoderCallerAuthority auth s) :=
  ⟨code.code, fun p x w => code.separate p x w.1⟩

private theorem encoderScopedStart {windows root auth s} (m : CallerEncoderStartMemory windows root auth s) :
    CallerEncoderStartMemory windows root (encoderCallerAuthority auth s) s := by
  let images := m.images
  refine ⟨⟨images.head, encoderScopedCode images.code, images.power, encoderScopedCode images.powerCode, images.mul,
    encoderScopedCode images.mulCode, images.freeze, encoderScopedCode images.freezeCode⟩,
    m.entry, m.active, m.point, m.read, ?_⟩
  intro j fit
  have grant := m.write j fit
  refine ⟨grant.1, grant.2, Or.inl ?_⟩
  rw [encoderCallerFloor, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

private theorem encoderScopedOutput {auth s} (m : FieldWriteBytes auth (s.regs.get .rdi) 32) :
    FieldWriteBytes (encoderCallerAuthority auth s) (s.regs.get .rdi) 32 := by
  intro j fit
  have grant := m j fit
  refine ⟨grant.1, grant.2, Or.inr ?_⟩
  rw [address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  exact fit

set_option maxRecDepth 8192 in
theorem callerEncoder_keepsOuter {windows root auth s}
    (memory : CallerEncoderStartMemory windows root auth s)
    (table : EncoderExponentMemory auth (imageBase windows root .pointEncode + 2384#64) s)
    (out : FieldWriteBytes auth (s.regs.get .rdi) 32) (separate : EncoderOutputSeparation s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (p : Val) (outside : 360 ≤ (p - encoderCallerFloor s).toNat)
    (outsideOutput : 32 ≤ (p - s.regs.get .rdi).toNat) :
    (encodeReturned (imageBase windows root .pointEncode) s).mem.read p = s.mem.read p := by
  have opening := encoderScopedStart memory
  have tbl : EncoderExponentMemory (encoderCallerAuthority auth s) (imageBase windows root .pointEncode + 2384#64) s :=
    ⟨table.read, fun j fit w => table.readonly j fit w.1, table.words⟩
  have body := callerEncoderBody_fromMemory opening tbl
  have finish := callerEncoder_tail opening body (encoderScopedOutput out) separate link
  have path := body.path.trans finish.path
  obtain ⟨_, trace⟩ := path
  exact trace.keepsReadOnly p (fun w => w.2.elim (Nat.not_lt_of_ge outside) (Nat.not_lt_of_ge outsideOutput))

end Crypto.Ed25519.PublicKey.X86_64
