import Proofs.BlsFp12Frobenius.X86CallGrants
import Proofs.BlsFpNeg.X86Serial

namespace Crypto.BlsFp12Frobenius.X86_64

variable [FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_read64 platformState)
open Crypto.ChaCha20.X86_64 (execute returnInstr return_effect)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.BlsFpNeg (modulus modulusWords negateWords)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords)
open Crypto.BlsFpNeg.X86_64 (clobbers body body_context keeps_unclobbered body_serial memoryWords program_end)

structure NegateReady (base : Val) (initial curr : Cpu) (i : Fin 6) (authority : Authority) : Prop where
  pc : curr.rip = negateSite base
  live : curr.ms = none
  src : curr.regs.get .rdi = laneAddr (input initial) i + 48#64
  dst : curr.regs.get .rsi = scratch initial + 48#64
  stack : curr.regs.get .rsp = scratch initial - 8#64
  returnSlot : curr.mem.readSize .q (curr.regs.get .rsp) = base + 159#64
  returnCanonical : canonical (base + 159#64) = true
  grants : BlsFpNeg.X86_64.Standard.ActualRules.EntryGrants (negateSite base) authority curr
  code : BlsFpNeg.X86_64.loaded BlsFpNeg.StandardImage.x86Instructions (negateSite base) curr
  modulusValue : readWords (byteView curr.mem) (Table.region base .negPool).base = modulusWords
  canonicalInput : (memoryWords curr (curr.regs.get .rdi)).value < modulus

theorem native_words (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

structure NegateEffect (before after : Cpu) : Prop where
  memory : byteView after.mem = writeWords (byteView before.mem) (before.regs.get .rsi)
    (negateWords (memoryWords before (before.regs.get .rdi)))
  pc : after.rip = before.mem.readSize .q (before.regs.get .rsp)
  stack : after.regs.get .rsp = before.regs.get .rsp + 8#64
  live : after.ms = none
  saved : ∀ i : Fin 6, after.regs.get (Crypto.X86_64.savedReg i) = before.regs.get (Crypto.X86_64.savedReg i)

private theorem link_away (p : Val) (i : Fin 8) :
    48 ≤ ((p - 8#64 + BitVec.ofNat 64 i.val) - (p + 48#64)).toNat := by
  have displacement : p - 8#64 + BitVec.ofNat 64 i.val - (p + 48#64) = BitVec.ofNat 64 i.val - 56#64 := by
    bv_omega
  rw [displacement]
  fin_cases i <;> decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 6500000 in
theorem negate_effect {base : Val} (c : Invocation base) {s : Cpu} (i : Fin 6)
    (ready : NegateReady base c.cpu s i c.authority) :
    let out := execute BlsFpNeg.X86_64.Standard.fullCode s
    ∃ events,
      BlsFpNeg.X86_64.Standard.ActualRules.Replay BlsFpNeg.StandardImage.x86Instructions (negateSite base) c.authority
        s BlsFpNeg.X86_64.Standard.fullCode events out ∧ NegateEffect s out := by
  have call : Crypto.BlsPsi.X86_64.NegCall (negateSite base) c.authority s := by
    refine ⟨ready.pc, ready.live, ready.code, ready.grants, c.wx, ?_, ready.canonicalInput, ?_, ?_⟩
    · rw [native_words, ← pool_matches]; exact ready.modulusValue
    · change canonical (s.mem.readSize .q (s.regs.get .rsp)) = true
      rw [ready.returnSlot]; exact ready.returnCanonical
    · intro j
      change 48 ≤ (s.regs.get .rsp + BitVec.ofNat 64 j.val - s.regs.get .rsi).toNat
      rw [ready.stack, ready.dst]
      exact link_away _ j
  have answer := Crypto.BlsPsi.X86_64.neg_effect call
  obtain ⟨events, replay⟩ := BlsFpNeg.X86_64.Standard.ActualRules.entry_path ready.pc ready.code ready.live ready.grants c.wx
  exact ⟨events, replay, answer.mem, answer.pc, answer.stack, answer.live, answer.regs⟩

end Crypto.BlsFp12Frobenius.X86_64
