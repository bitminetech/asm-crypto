import Proofs.Ed25519PublicKey.X86CallerPointMul

namespace Crypto.Ed25519.PublicKey.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority callerStack)
open Crypto.HMACSHA256.X86_64 (savedBase)
open Crypto.ARM64.Imported (address_delta)

def pointCallerFloor (s : Cpu) : Val := s.regs.get .rsp - 1160#64

private def pointCallerAuthority (auth : Authority) (s : Cpu) : Authority :=
  {auth with writable := fun p => auth.writable p ∧ (p - pointCallerFloor s).toNat < 1360}

private theorem outerCode {auth s base image} (code : CodeAuthority image base auth) :
    CodeAuthority image base (pointCallerAuthority auth s) :=
  ⟨code.code, fun p x w => code.separate p x w.1⟩

private theorem pointCallerLocal (s : Cpu) : callerStack s 392#64 = pointCallerFloor s + 720#64 := by
  simp only [callerStack, pointCallerFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  rfl

private theorem restrictPointCaller {windows root auth s} (mem : PointMulCallerMemory windows root auth s) :
    PointMulCallerMemory windows root (pointCallerAuthority auth s) s := by
  let r := pointCallerAuthority auth s
  have images : CallerRoundImages windows root r s :=
    ⟨mem.images.pointText, outerCode mem.images.pointCode,
    fun op => ⟨(mem.images.cores op).text, outerCode (mem.images.cores op).code, (mem.images.cores op).fields,
      fun f => outerCode ((mem.images.cores op).fieldCode f)⟩⟩
  have source := mem.entry
  let shape := pointMulEntry_fromMemory source
  have frame : pointRoundStackFloor (mulEntered s) = pointCallerFloor s := by
    rw [pointRoundStackFloor, shape.stack, pointCallerLocal, BitVec.add_sub_cancel]
  have out : s.regs.get .rdi = pointCallerFloor s + 1232#64 := by
    rw [mem.target]
    simp only [pointCallerFloor, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨⟨source.text, outerCode source.code, source.pc, source.live, ?_, source.table⟩, images,
    ⟨mem.frame.read, ?_⟩, ⟨mem.coefficient.bytes, mem.coefficient.scratch, mem.coefficient.link⟩,
    mem.scalar, ?_, mem.target, mem.saved, mem.link⟩
  · intro j fit
    have grant := source.writes j fit
    refine ⟨grant.1, grant.2, ?_⟩
    rw [pointCallerLocal, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 720 = 720#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have grant := mem.frame.write j fit
    refine ⟨grant.1, grant.2, ?_⟩
    rw [frame, address_delta, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega
  · intro j fit
    have grant := mem.out j fit
    refine ⟨grant.1, grant.2, ?_⟩
    rw [out, BitVec.add_assoc, address_delta, ← show BitVec.ofNat 64 1232 = 1232#64 from rfl,
      ← BitVec.ofNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    omega

theorem callerPointMul_keepsOuter {windows root auth s} (mem : PointMulCallerMemory windows root auth s)
    (p : Val) (away : 1360 ≤ (p - pointCallerFloor s).toNat) :
    (mulReturned s).mem.read p = s.mem.read p := by
  have ran := callerPointMul_fromMemory (restrictPointCaller mem)
  obtain ⟨_, path⟩ := ran.native
  exact path.keepsReadOnly p (fun w => (Nat.not_lt_of_ge away) w.2)

end Crypto.Ed25519.PublicKey.X86_64
