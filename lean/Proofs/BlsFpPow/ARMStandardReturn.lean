import Proofs.BlsFpPow.ARMStandardOutput
import Proofs.BlsFpPow.ARMReturn

namespace Crypto.BlsFpPow.ARM64.Standard

open Arm64
open Crypto.Poly1305 (Word)
open Crypto.ARM64.Imported
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFpPow.ARM64 (savedArea saved_base fullStack localBase leave release release_sp leave_split release_effect Returned)
open Crypto.HMACSHA256.ARM64 (frameMem savedRegister read64_eq_of_cells writeWords_word)
open Crypto.Kzg.FrInverse.ARM64 (Restoration restore_effect subregion_member subregion_valid)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)

structure ReturnArea {base : Word} (c : Invocation base) (s : State) : Prop where
  stack : s.sp = localBase c.cpu
  readable : ∀ i : Fin 12, s.mem.canRead ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) 8 = true
  saved : ∀ p, (savedArea c.cpu).Contains p → s.mem.cells p = (frameMem c.cpu 96#64).cells p

theorem ReturnArea.word {base : Word} {c : Invocation base} {s : State} (f : ReturnArea c s)
    (i : Fin 12) : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
  have valid : (savedArea c.cpu).Valid := subregion_valid c.validStack (by change 848 + 96 ≤ 944; decide)
  have fromFrame : s.mem.read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) =
      (frameMem c.cpu 96#64).read64 ((savedArea c.cpu).base + BitVec.ofNat 64 (8 * i.val)) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact f.saved _ (caller_region_contains_offset _ valid _ (by
      change 8 * i.val + j.val < 96
      have := i.isLt; have := j.isLt; omega))
  rw [fromFrame, saved_base, frameMem]
  exact writeWords_word _ _ _ 12 _ i.isLt (by decide)

set_option maxRecDepth 20000 in
theorem ReturnArea.restoration {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s) :
    Restoration c.cpu (release s) := by
  have savedSP : (release s).sp = c.cpu.sp - 96#64 := by rw [release_sp, f.stack, localBase]; bv_omega
  have alignment : (c.cpu.sp - 96#64) &&& 15#64 = 0#64 :=
    Crypto.BlsFpToBytes.ARM64.stack_aligned_sub c.cpu.sp 96#64 (beq_iff_eq.mp c.stackAligned) (by decide)
  have aligned : (release s).spAligned = true := by unfold State.spAligned; rw [savedSP, alignment]; rfl
  have read (i : Fin 12) : (release s).mem.canRead ((release s).sp + BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    change s.mem.canRead _ 8 = true
    rw [savedSP, ← saved_base]
    exact f.readable i
  have preserved (i : Fin 12) : (release s).mem.read64 ((release s).sp + BitVec.ofNat 64 (8 * i.val)) =
      c.cpu.readReg64 (savedRegister i.val) := by
    change s.mem.read64 _ = _
    rw [savedSP, ← saved_base]
    exact f.word i
  exact ⟨savedSP, aligned, read, preserved⟩

set_option maxRecDepth 20000 in
theorem restore_saved {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s) :
    Returned c.cpu s (runDecoded leave s) := by
  have facts := restore_effect (f.restoration c)
  rw [leave_split]
  exact ⟨facts.1, facts.2.1, facts.2.2.1, facts.2.2.2.1, facts.2.2.2.2⟩

theorem return_bytes : Checked 472 leave := by decide +kernel

theorem return_frame (s : State) : RegisterFrame (fun r => decide (r = 0)) s (runDecoded leave s) :=
  decoded_register_frame _ _ _ (by decide +kernel)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem return_path {base : Word} (c : Invocation base) {s : State} (f : ReturnArea c s)
    (site : s.pc = base + 472#64) (live : s.status = .Running)
    (code : (imageAt base .wrapper).CodeLoaded s.mem) :
    ∃ events, LinkedExecution (imageAt base) s events (runDecoded leave s) ∧
      Returned c.cpu s (runDecoded leave s) ∧ (runDecoded leave s).readReg64 .x0 = s.readReg64 .x0 := by
  have returned := restore_saved c f
  obtain ⟨events, _, walk⟩ := wrapper_fragment return_bytes site code (returned.status.trans live)
  exact ⟨events, walk, returned, (return_frame s).regs 0#5 (by decide)⟩


set_option maxRecDepth 20000 in
set_option maxHeartbeats 10000000 in
theorem complete_from_seeded_table {base : Word} (c : Invocation base) {s : State} (a : EthLib.Cryptography.Bls.Fp)
    (seeded : TableAt c s a 2)
    (wrapper : (imageAt base .wrapper).CodeLoaded s.mem)
    (product : (imageAt base .product).CodeLoaded s.mem) :
    ∃ out events, LinkedExecution (imageAt base) s events out ∧
      (Crypto.BlsFpNeg.ARM64.readWords out.mem (outputArea c.cpu).base).value = powerValue a c.exponentWords.value ∧
      out.pc = c.cpu.readReg64 .lr ∧ out.sp = c.cpu.sp ∧ out.status = .Running ∧ out.readReg64 .x0 = 0#64 ∧
      (∀ i : Fin 12, out.readReg64 (savedRegister i.val) = c.cpu.readReg64 (savedRegister i.val)) ∧
      (∀ p, ¬(fullStack c.cpu).Contains p → ¬(outputArea c.cpu).Contains p → out.mem.cells p = c.cpu.mem.cells p) := by
  obtain ⟨mid, early, body, entry⟩ := from_seeded_table c a seeded wrapper product
  obtain ⟨before, middle, output, value, other, pc, stack, live, status, code, _⟩ := output_copy c a entry
    (body.keeps_code wrapper) (body.keeps_code product)
  have saveValid : (savedArea c.cpu).Valid := subregion_valid c.validStack (by change 848 + 96 ≤ 944; decide)
  have area : ReturnArea c before := by
    refine ⟨stack.trans entry.work.stack, ?_, ?_⟩
    · intro i
      apply linked_keeps_read output
      apply entry.work.readable
      exact caller_region_read _ _ saveValid
        (fun p here => c.stackRead p (subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) here))
        _ _ (by change 8 * i.val + 8 ≤ 96; have := i.isLt; omega)
    · intro p saved
      have inside : (fullStack c.cpu).Contains p := subregion_member c.validStack (by change 848 + 96 ≤ 944; decide) saved
      exact (other p (fun written => c.stackOutput p ⟨inside, written⟩)).trans (entry.work.saved p saved)
  obtain ⟨late, path, returned, x0⟩ := return_path c area pc live code
  have full := (body.append output).append path
  refine ⟨_, (early ++ middle) ++ late, full, ?_, returned.pc, returned.sp, returned.status.trans live, x0.trans status, returned.preserved, ?_⟩
  · rw [returned.memory]; exact value
  · intro p outside outputApart
    rw [returned.memory]
    exact (other p outputApart).trans (entry.work.sameOutsideStack p outside)

end Crypto.BlsFpPow.ARM64.Standard
