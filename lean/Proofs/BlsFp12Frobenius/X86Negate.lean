import Proofs.BlsFp12Frobenius.X86CallGrants
import Proofs.BlsFpNeg.X86Serial

namespace Crypto.BlsFp12Frobenius.X86_64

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
  src : curr.regs.get .rsi = laneAddr (input initial) i + 48#64
  dst : curr.regs.get .rdi = scratch initial + 48#64
  stack : curr.regs.get .rsp = scratch initial - 8#64
  returnSlot : curr.mem.readSize .q (curr.regs.get .rsp) = base + 159#64
  returnCanonical : canonical (base + 159#64) = true
  grants : BlsFpNeg.X86_64.Grants (negateSite base) authority curr
  code : BlsFpNeg.X86_64.loaded BlsFpNeg.x86Instructions (negateSite base) curr
  modulusValue : readWords (byteView curr.mem) (Table.region base .pool).base = modulusWords
  canonicalInput : (memoryWords curr (curr.regs.get .rsi)).value < modulus

theorem native_words (s : Cpu) (p : Val) : memoryWords s p = readWords (byteView s.mem) p := by
  simp only [memoryWords, readWords, byteView_read64]

private theorem keeps_gpr (instructions : List Instr) (s : Cpu) (live : s.ms = none)
    (within : ∀ i ∈ instructions, i ∈ body) (r : GPR) (kept : r ∉ clobbers) :
    (execute instructions s).regs.get r = s.regs.get r := by
  induction instructions generalizing s with
  | nil => rfl
  | cons i tail ih =>
    obtain ⟨after, unchanged⟩ := body_context i (within _ (by simp)) s live
    exact (ih _ after (fun i hi => within i (List.mem_cons_of_mem _ hi))).trans
      (unchanged r (keeps_unclobbered i (within _ (by simp)) r kept))

structure NegateEffect (before after : Cpu) : Prop where
  memory : byteView after.mem = writeWords (byteView before.mem) (before.regs.get .rdi)
    (negateWords (memoryWords before (before.regs.get .rsi)))
  pc : after.rip = before.mem.readSize .q (before.regs.get .rsp)
  stack : after.regs.get .rsp = before.regs.get .rsp + 8#64
  live : after.ms = none
  saved : ∀ r, r ∉ clobbers → r ≠ .rsp → after.regs.get r = before.regs.get r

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
    let out := execute BlsFpNeg.X86_64.program s
    ∃ events,
      BlsFpNeg.X86_64.Replay BlsFpNeg.x86Instructions (negateSite base) c.authority
        s BlsFpNeg.X86_64.program events out ∧ NegateEffect s out := by
  let before := execute body s
  have regs (r : GPR) (h : r ∉ clobbers) : before.regs.get r = s.regs.get r :=
    keeps_gpr body s ready.live (fun _ h => h) r h
  have constants : memoryWords s (s.rip + BitVec.ofNat 64 BlsFpNeg.x86ModulusOffset) = modulusWords := by
    rw [ready.pc, ← pool_matches, native_words]
    exact ready.modulusValue
  obtain ⟨memory, running, _⟩ := body_serial s ready.live constants ready.canonicalInput
  have sp := regs .rsp (by decide)
  have pureReturn : before.mem.readSize .q (before.regs.get .rsp) = s.mem.readSize .q (s.regs.get .rsp) := by
    rw [sp, byteView_read64, byteView_read64, memory, ready.dst, ready.stack]
    unfold BlsFpNeg.X86_64.writeWords
    apply read64_eq_of_cells
    intro j
    exact writeWords_outside _ _ _ _ _ (link_away (scratch c.cpu) j)
  have active : before.stopped = false := by simp [Cpu.stopped, show before.ms = none from running]
  obtain ⟨events, executed⟩ := BlsFpNeg.X86_64.path ready.pc ready.code ready.live ready.grants c.wx
  refine ⟨events, executed, ?_⟩
  rw [program_end s, return_effect before active (by rw [pureReturn, ready.returnSlot]; exact ready.returnCanonical)]
  have bodyMemory : byteView before.mem = _ := memory
  refine ⟨bodyMemory, pureReturn, ?_, running, ?_⟩
  · rw [Regs.get_set_same, sp]
  · intro r keep away
    rw [Regs.get_set_ne _ _ _ _ (Ne.symm away)]
    exact regs r keep

end Crypto.BlsFp12Frobenius.X86_64
