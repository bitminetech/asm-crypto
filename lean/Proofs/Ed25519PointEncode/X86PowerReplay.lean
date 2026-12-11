import Proofs.Ed25519PointEncode.X86PowerArguments

namespace Crypto.Ed25519.PointEncode.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64 (MachineSeedAccess MachineSeedPath MachineSeedCallView SeedCallPlacement
  seedDecode seedCall seedCallAccess machineSeedCall_replays)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.Ed25519.PublicKey.X86_64 (checkedFragment fragmentPlacement_fromText fragment_keepsText observedDataGrants)

theorem powerPreparedSite {base : Val} (c : Invocation base) :
    (powerPrepared (saved c.cpu)).rip = base + 34#64 := by
  rw [(powerArguments _ (saved_layout c).2.1).pc, (saved_layout c).1, BitVec.add_assoc]
  rfl

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem powerArgumentGrants (auth : Authority) (s : Cpu) :
    observedDataGrants auth encodePowerArgs s := by
  simp [encodePowerArgs, observedDataGrants, encoderMov, encoderLea,
    Crypto.BlsFpNeg.X86_64.localAccesses, Crypto.Poly1305.X86_64.localAccesses,
    Crypto.HMACSHA256.X86_64.localAccesses, Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess]

theorem powerArgumentPlacement {base : Val} (c : Invocation base) :
    MachineSeedAccess seedDecode encodeImage base c.auth (saved c.cpu) encodePowerArgs := by
  have text := fragment_keepsText (saved_placement c) c.encodingCode c.code
  have checked : checkedFragment seedDecode encodeImage 14 encodePowerArgs = true := by decide +kernel
  exact fragmentPlacement_fromText checked (saved_layout c).1 text c.encodingCode
    (powerArgumentGrants c.auth (saved c.cpu)) (powerArguments _ (saved_layout c).2.1).live

theorem powerArgumentPath {base : Val} (c : Invocation base) :
    MachineSeedPath seedDecode encodeImage base c.auth c.cpu (powerPrepared (saved c.cpu)) :=
  (saved_path c).trans (MachineSeedPath.fragment (powerArgumentPlacement c))

def powerDisplacement : Val := BitVec.ofNat 64 powerOffset - 39#64

def powerEntry (s : Cpu) := step (seedCall powerDisplacement) (powerPrepared (saved s))

theorem powerArgumentStack {base : Val} (c : Invocation base) :
    (powerPrepared (saved c.cpu)).regs.get .rsp = c.cpu.regs.get .rsp - 152#64 :=
  (powerArguments _ (saved_layout c).2.1).stack.trans (saved_layout c).2.2.1

theorem powerCallTarget {base : Val} (c : Invocation base) :
    (powerPrepared (saved c.cpu)).rip + 5#64 + powerDisplacement = powerBase base := by
  rw [powerPreparedSite c, BitVec.add_assoc, BitVec.add_assoc]
  rfl

set_option maxRecDepth 12000 in
set_option maxHeartbeats 3000000 in
theorem powerCallPlacement {base : Val} (c : Invocation base)
    (text : loaded encodeImage base (powerPrepared (saved c.cpu))) :
    SeedCallPlacement encodeImage base c.auth (powerPrepared (saved c.cpu)) 34 powerDisplacement := by
  refine ⟨powerPreparedSite c, text, (powerArguments _ (saved_layout c).2.1).live, ⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨j, fit, rfl⟩
    change j < 5 at fit
    rw [powerPreparedSite c, BitVec.add_assoc, ← show BitVec.ofNat 64 34 = 34#64 from rfl, ← BitVec.ofNat_add]
    have bound : 39 ≤ Crypto.Keccak256.byteLength encodeImage := by decide +kernel
    exact c.encodingCode.code _ (by omega)
  · intro access found p hit
    simp only [seedCallAccess, List.mem_singleton] at found
    subst access
    obtain ⟨j, fit, rfl⟩ := hit
    change j < 8 at fit
    rw [powerArgumentStack c]
    have address : c.cpu.regs.get .rsp - 152#64 - 8#64 + BitVec.ofNat 64 j =
        (stackRegion c.cpu).base + BitVec.ofNat 64 (232 + j) := by
      change c.cpu.regs.get .rsp - 152#64 - 8#64 + BitVec.ofNat 64 j =
        c.cpu.regs.get .rsp - 392#64 + BitVec.ofNat 64 (232 + j)
      rw [BitVec.ofNat_add]
      bv_omega
    rw [address]
    have within := caller_region_contains_offset _ c.stackValid (232 + j) (by change 232 + j < 392; omega)
    exact ⟨c.addresses _ (.inr (.inl within)), c.stackWrite _ within⟩
  · rw [powerCallTarget c]
    have length : 0 < Crypto.Keccak256.byteLength Crypto.Ed25519.FePow.X86_64.instructions := by decide +kernel
    simpa only [BitVec.ofNat_eq_ofNat, BitVec.add_zero] using (c.powerCode.code 0 length).1

theorem powerDirectPath {base : Val} (c : Invocation base) :
    MachineSeedCallView seedDecode encodeImage base c.auth (powerPrepared (saved c.cpu)) (powerEntry c.cpu)
      powerDisplacement := by
  have text := fragment_keepsText (powerArgumentPlacement c) c.encodingCode
    (fragment_keepsText (saved_placement c) c.encodingCode c.code)
  exact machineSeedCall_replays seedDecode encodeImage base c.auth _ 34 powerDisplacement
    (by decide) encode_decodes.2.2.2.2.2.2.2.2.1 (powerCallPlacement c text)

end Crypto.Ed25519.PointEncode.X86_64
