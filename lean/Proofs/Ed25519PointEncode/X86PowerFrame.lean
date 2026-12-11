import Proofs.Ed25519PointEncode.X86PowerReplay

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.HMACSHA256.X86_64 (direct_call store64_outside)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (fragment_keepsOtherText)
open Crypto.ARM64.Imported (caller_region_contains_offset address_reconstruct caller_outside_delta)

private theorem branchCanonical {base : Val} (c : Invocation base) :
    canonical ((powerPrepared (saved c.cpu)).rip + 5#64 + powerDisplacement) = true := by
  rw [powerCallTarget c]
  have length : 0 < Crypto.Keccak256.byteLength Crypto.Ed25519.FePow.X86_64.instructions := by decide +kernel
  simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (c.powerCode.code 0 length).1

theorem powerEntry_effect {base : Val} (c : Invocation base) :
    let pre := powerPrepared (saved c.cpu)
    powerEntry c.cpu = (pre.push .q (pre.rip + 5#64)).setRip (powerBase base) := by
  change step _ _ = _
  rw [show Crypto.SHA512Block.X86_64.seedCall powerDisplacement = ⟨.call (.rel powerDisplacement), 5⟩ from rfl]
  rw [direct_call _ _ (powerArguments _ (saved_layout c).2.1).live (branchCanonical c), powerCallTarget c]

theorem powerEntry_reg {base : Val} (c : Invocation base) (r : GPR) (off : r ≠ .rsp) :
    (powerEntry c.cpu).regs.get r = (powerPrepared (saved c.cpu)).regs.get r := by
  rw [powerEntry_effect c]
  simp [Cpu.push, Cpu.setRip, Cpu.setReg, Cpu.writeMem, Regs.get_set_ne, Ne.symm off]

theorem powerEntry_sp {base : Val} (c : Invocation base) :
    (powerEntry c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 160#64 := by
  rw [(powerDirectPath c).stack, powerArgumentStack c]
  bv_omega

theorem powerEntry_source {base : Val} (c : Invocation base) :
    (powerEntry c.cpu).regs.get .rdi = (inputRegion c.cpu).base + 64#64 := by
  rw [powerEntry_reg c .rdi (by decide), (powerArguments _ (saved_layout c).2.1).source,
    (saved_layout c).2.2.2 .rdi (by decide)]
  rfl

theorem powerEntry_exponent {base : Val} (c : Invocation base) :
    (powerEntry c.cpu).regs.get .rsi = (exponentRegion base).base := by
  rw [powerEntry_reg c .rsi (by decide), (powerArguments _ (saved_layout c).2.1).exponent,
    (saved_layout c).1, BitVec.add_assoc]
  rfl

theorem powerEntry_output {base : Val} (c : Invocation base) :
    (powerEntry c.cpu).regs.get .rdx = c.cpu.regs.get .rsp - 152#64 := by
  rw [powerEntry_reg c .rdx (by decide), (powerArguments _ (saved_layout c).2.1).inverse,
    (saved_layout c).2.2.1]

theorem powerEntry_keepsText {base otherBase : Val} (c : Invocation base) {text : List (Array UInt8)}
    (code : CodeAuthority text otherBase c.auth) (original : loaded text otherBase c.cpu) :
    loaded text otherBase (powerEntry c.cpu) := by
  have before := fragment_keepsOtherText (powerArgumentPlacement c) code
    (fragment_keepsOtherText (saved_placement c) code original)
  intro i hi
  let p := otherBase + BitVec.ofNat 64 i
  have execute := (code.code i hi).2
  have outside : 8 ≤ (p - ((powerPrepared (saved c.cpu)).regs.get .rsp - 8#64)).toNat := by
    by_contra! inside
    have hit : Crypto.X86_64.DataByte ⟨true, (powerPrepared (saved c.cpu)).regs.get .rsp - 8#64, 8⟩ p :=
      ⟨_, inside, (address_reconstruct _ _).symm⟩
    have write := (powerDirectPath c).grant.2 _ (by simp [Crypto.SHA512Block.X86_64.seedCallAccess]) p hit
    exact code.separate p execute write.2
  have keeps : (powerEntry c.cpu).mem.read p = (powerPrepared (saved c.cpu)).mem.read p := by
    rw [powerEntry_effect c]
    exact store64_outside _ _ _ p outside
  simpa only [p, keeps] using before i hi

end Crypto.Ed25519.PointEncode.X86_64
