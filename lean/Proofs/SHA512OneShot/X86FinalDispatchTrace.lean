import Proofs.SHA512OneShot.X86CallerLengthTrace
import Proofs.SHA512OneShot.X86CompressorPlacement
import Proofs.SHA512OneShot.X86CallerLastBlock

namespace Crypto.SHA512OneShot.X86_64

open X86 Crypto.Baseline
open Crypto.SHA512Block.X86_64
open Crypto.X86_64.FieldReplay (loaded decodeAt)
open Crypto.Poly1305.X86_64 (CodeAuthority)
open Crypto.Ed25519.PublicKey.X86_64 (fragmentPlacement_fromText fragment_keepsText checkedFragment)
open Crypto.Reference.SHA512Block (Block)

private def argsEvents (pc : Val) : List Crypto.X86_64.Event :=
  [(pc, finalCompressArgs[0]!, []), (pc + 3#64, finalCompressArgs[1]!, []),
    (pc + 6#64, finalCompressArgs[2]!, [])]

private theorem args_observed (s : Cpu) (live : s.ms = none) :
    blockObservation finalCompressArgs s = argsEvents s.rip := by
  simp [blockObservation, finalCompressArgs, argsEvents, Crypto.BlsFpNeg.X86_64.localAccesses,
    Crypto.Poly1305.X86_64.localAccesses, Crypto.HMACSHA256.X86_64.localAccesses,
    Crypto.X86_64.dataAccesses, Crypto.X86_64.operandAccess, step, Cpu.stopped, live,
    wellFormed2, Operand.isMem, Cpu.readOperand, Cpu.writeOperand, Cpu.setRip, Cpu.setReg, BitVec.add_assoc]

structure CompressionSite (base : Val) (auth : Authority) (s : Cpu) (off : Nat) : Prop where
  text : loaded finalImage base s
  code : CodeAuthority finalImage base auth
  pc : s.rip = base + BitVec.ofNat 64 off
  live : s.ms = none
  linkWrite : ∀ j < 8, canonical (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧
    auth.writable (s.regs.get .rsp - 8#64 + BitVec.ofNat 64 j)

structure FinalDispatchEncoding (off : Nat) (disp : Val) : Prop where
  args : checkedFragment seedDecode finalImage off finalCompressArgs = true
  call : decodeAt seedDecode finalImage (off + 11) = some (seedCall disp)

private theorem dispatchArgs {base auth s off} (site : CompressionSite base auth s off)
    (enc : checkedFragment seedDecode finalImage off finalCompressArgs = true) :
    FinalAccess base auth s finalCompressArgs :=
  fragmentPlacement_fromText (off := off) enc site.pc site.text site.code
    ⟨⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, ⟨[], rfl, by simp⟩, trivial⟩
    (finalArgs_effect s site.live).live

private theorem dispatchCall {base auth s off disp} (site : CompressionSite base auth s off)
    (enc : FinalDispatchEncoding off disp) (bounds : off + 16 ≤ Crypto.Keccak256.byteLength finalImage)
    (canonicalTarget : canonical (s.rip + 16#64 + disp) = true) :
    SeedCallPlacement finalImage base auth (run finalCompressArgs s) (off + 11) disp := by
  let u := run finalCompressArgs s
  have view := finalArgs_effect s site.live
  have pos : u.rip = base + BitVec.ofNat 64 (off + 11) := by
    rw [show u.rip = _ from view.cursor, site.pc, BitVec.ofNat_add, BitVec.add_assoc]
  refine ⟨pos, fragment_keepsText (dispatchArgs site enc.args) site.code site.text, view.live, ⟨?_, ?_⟩, ?_⟩
  · rintro p ⟨j, fit, rfl⟩
    rw [pos, BitVec.add_assoc, ← BitVec.ofNat_add]
    change j < 5 at fit
    exact site.code.code _ (by omega)
  · intro a member p byte
    rw [seedCallAccess, List.mem_singleton] at member
    subst a
    obtain ⟨j, fit, rfl⟩ := byte
    change canonical (u.regs.get .rsp - 8#64 + BitVec.ofNat 64 j) = true ∧ _
    rw [show u.regs.get .rsp = _ from view.stack]
    exact site.linkWrite j fit
  · rw [show u.rip = _ from view.cursor, BitVec.add_assoc (s.rip)]
    exact canonicalTarget

set_option maxRecDepth 8192 in
theorem finalDispatch_trace {base authA authB s t off disp}
    (left : CompressionSite (base + 400#64) authA s off)
    (right : CompressionSite (base + 400#64) authB t off)
    (enc : FinalDispatchEncoding off disp) (bounds : off + 16 ≤ Crypto.Keccak256.byteLength finalImage)
    (fit : off + 11 < 2^64)
    (sp : s.regs.get .rsp = t.regs.get .rsp)
    (canA : canonical (s.rip + 16#64 + disp) = true)
    (canB : canonical (t.rip + 16#64 + disp) = true) :
    ∃ es, LinkedReplay base authA s es (step (seedCall disp) (run finalCompressArgs s)) ∧
      LinkedReplay base authB t es (step (seedCall disp) (run finalCompressArgs t)) ∧ es.length = 4 := by
  have observation : blockObservation finalCompressArgs s = blockObservation finalCompressArgs t := by
    rw [args_observed _ left.live, args_observed _ right.live, left.pc, right.pc]
  obtain ⟨_, p, q⟩ := seedReplay_matched (dispatchArgs left enc.args) (dispatchArgs right enc.args) observation
  have vs := finalArgs_effect s left.live
  have vt := finalArgs_effect t right.live
  obtain ⟨_, p', q', count⟩ := call_matched (finalFetch base) (dispatchCall left enc bounds canA)
    (dispatchCall right enc bounds canB) fit enc.call (vs.stack.trans (sp.trans vt.stack.symm))
  exact ⟨_, (LinkedReplay.fromScalar (finalFetch base) p).append p',
    (LinkedReplay.fromScalar (finalFetch base) q).append q', by
      rw [List.length_append, p.event_count, count]; rfl⟩

theorem extraDispatchEncoding : FinalDispatchEncoding 73 183#64 := ⟨by decide +kernel, by decide +kernel⟩
theorem lastDispatchEncoding : FinalDispatchEncoding 140 116#64 := ⟨by decide +kernel, by decide +kernel⟩

end Crypto.SHA512OneShot.X86_64
