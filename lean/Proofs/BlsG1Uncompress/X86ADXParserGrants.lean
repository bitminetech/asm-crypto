import Proofs.BlsG1Uncompress.X86ADXParserStack

set_option maxRecDepth 20000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG1Uncompress.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def adxWrapperCodeRegion (base : Val) : Region :=
  ⟨base, Crypto.Keccak256.byteLength Crypto.BlsG1Uncompress.ADX.x86Instructions⟩

private theorem fetch_window {base : Val} {rights : Authority} {s : Cpu} {i : Instr} (off : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off)
    (valid : (adxWrapperCodeRegion base).Valid)
    (codeRights : ∀ p, (adxWrapperCodeRegion base).Contains p → canonical p = true ∧ rights.executable p)
    (within : off + i.len ≤ (adxWrapperCodeRegion base).bytes) :
    ∀ p, DataByte ⟨false, s.rip, i.len⟩ p → canonical p = true ∧ rights.executable p := by
  rintro _ ⟨j, bound, rfl⟩
  change j < i.len at bound
  rw [pc, BitVec.add_assoc, ← BitVec.ofNat_add]
  exact codeRights _ (caller_region_contains_offset _ valid (off + j) (by omega))

/-- The parser setup and call need only wrapper code fetch grants and an
    eight-byte writable call-link slot. -/
theorem adx_parser_setup_grants {base : Val} {rights : Authority} (s : Cpu)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (valid : (adxWrapperCodeRegion base).Valid)
    (codeRights : ∀ p, (adxWrapperCodeRegion base).Contains p → canonical p = true ∧ rights.executable p)
    (linkValid : (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Valid)
    (linkRights : ∀ p, (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Contains p → canonical p = true ∧ rights.writable p) :
    PermittedAccesses rights s adxParserFirst [] ∧
    PermittedAccesses rights (step adxParserFirst s) adxParserSecond [] ∧
    PermittedAccesses rights (step adxParserSecond (step adxParserFirst s)) adxParserCall
      [⟨true, (step adxParserSecond (step adxParserFirst s)).regs.get .rsp - 8#64, 8⟩] := by
  let mid := step adxParserFirst s
  let ready := step adxParserSecond mid
  have first := Crypto.Poly1305.X86_64.lea_word_effect s .rdi .rsp 144 8 live
  change mid = _ at first
  have liveMid : mid.ms = none := by rw [first]; exact live
  have second := Crypto.Poly1305.X86_64.lea_word_effect mid .rsi .rsp 0 4 liveMid
  change ready = _ at second
  have midpc : mid.rip = base + 0x186#64 := by rw [first, pc, BitVec.add_assoc]; rfl
  have readypc : ready.rip = base + 0x18a#64 := by rw [second, midpc, BitVec.add_assoc]; rfl
  have readysp : ready.regs.get .rsp = s.regs.get .rsp := by
    rw [second, first]
    simp (config := {decide := true}) [Regs.get_set_ne]
  refine ⟨⟨fetch_window 0x17e pc valid codeRights (by change 0x17e + 8 ≤ Crypto.Keccak256.byteLength Crypto.BlsG1Uncompress.ADX.x86Instructions; decide +kernel), ?_⟩,
    ⟨fetch_window 0x186 midpc valid codeRights (by change 0x186 + 4 ≤ Crypto.Keccak256.byteLength Crypto.BlsG1Uncompress.ADX.x86Instructions; decide +kernel), ?_⟩,
    ⟨fetch_window 0x18a readypc valid codeRights (by change 0x18a + 5 ≤ Crypto.Keccak256.byteLength Crypto.BlsG1Uncompress.ADX.x86Instructions; decide +kernel), ?_⟩⟩
  · simp
  · simp
  · intro a member p byte
    have only : a = ⟨true, ready.regs.get .rsp - 8#64, 8⟩ := by simpa using member
    subst a
    obtain ⟨j, hj, rfl⟩ := byte
    rw [readysp]
    exact linkRights _ (caller_region_contains_offset _ linkValid j (by change j < 8; exact hj))

theorem adx_parent_setup_of_local {base : Val} {rights : Authority} (s : Cpu)
    (c : ADXParserEntry (adxParseAt base))
    (entry : c.cpu = adxParserEntryState s)
    (pc : s.rip = base + 0x17e#64) (live : s.ms = none)
    (image : Crypto.X86_64.FieldReplay.loaded Crypto.BlsG1Uncompress.ADX.x86Instructions base s)
    (valid : (adxWrapperCodeRegion base).Valid)
    (codeRights : ∀ p, (adxWrapperCodeRegion base).Contains p → canonical p = true ∧ rights.executable p)
    (linkValid : (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Valid)
    (linkRights : ∀ p, (⟨s.regs.get .rsp - 8#64, 8⟩ : Region).Contains p → canonical p = true ∧ rights.writable p) :
    ADXParentSetup base s rights c.invocation := by
  have grants := adx_parser_setup_grants s pc live valid codeRights linkValid linkRights
  exact ⟨pc, image, live, grants.1, grants.2.1, grants.2.2, entry⟩

end Crypto.BlsG1Uncompress.X86_64
