import Proofs.BlsFp2Inverse.X86MulOperands

namespace Crypto.BlsFp2Inverse.X86_64

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.BlsFpMul.X86_64 (Inputs pushed pushed_byte scratchRegion stackRegion readLimbs pack_words
  modulusWords constantWord savedBase)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

theorem spill_within (s : Cpu) (p : Val) (inside : (scratchRegion s).Contains p) :
    (stackRegion s).Contains p := by
  change (savedBase s).toNat ≤ p.toNat ∧ p.toNat < (savedBase s).toNat + 56 at inside
  change (savedBase s).toNat ≤ p.toNat ∧ p.toNat < (savedBase s).toNat + 64
  exact ⟨inside.1, by have h := inside.2; omega⟩

private theorem read_of_cells {m n : Mem} {p : Val}
    (same : (byteView m).cells p = (byteView n).cells p) : m.read p = n.read p := by
  rw [← Crypto.X86_64.byteView_read m p, ← Crypto.X86_64.byteView_read n p]
  exact Crypto.ARM64.Imported.read8_of_cell p same

attribute [local irreducible] pushed

theorem spill_keeps (s : Cpu) (valid : (scratchRegion s).Valid) (r : Region)
    (apart : (scratchRegion s).Disjoint r) :
    ∀ p, r.Contains p → (pushed s).mem.read p = s.mem.read p := by
  intro p cell
  have off := caller_outside_delta (scratchRegion s) valid p (fun hit => apart p ⟨hit, cell⟩)
  change 56 ≤ (p - savedBase s).toNat at off
  exact read_of_cells (m := (pushed s).mem) (n := s.mem) (pushed_byte s p off)

theorem multiply_run {base : Val} {c : Invocation base} {site : Site} {before entry : Cpu}
    (kind : site.operation = .multiply) (regs : ChildRegisters site base c.cpu before entry)
    (ctx : CallContext c entry) (input : Inputs entry (codeBase base .multiply)) :
    let out := execute Crypto.BlsFpMul.X86_64.code entry
    ∃ (events : List Event) (answer : Crypto.BlsFpNeg.Words),
      LinkedReplay (family base) c.authority entry events out ∧
      Crypto.BlsFpMul.X86_64.NativeResult entry out answer ∧
      events = Crypto.BlsFpMul.X86_64.observe Crypto.BlsFpMul.X86_64.code entry := by
  have pointers := mul_pointers kind regs
  have result : Crypto.BlsFpMul.X86_64.resultRegion entry =
      site.destination.area (layout c.cpu) := by
    unfold Crypto.BlsFpMul.X86_64.resultRegion
    rw [pointers.result]
    cases site <;> rfl
  have apart : (stackRegion entry).Disjoint (Crypto.BlsFpMul.X86_64.resultRegion entry) := by
    rw [result]
    intro p hit
    exact nestedFrame_apart_slot c _ (tracked_destination site) p
      ⟨multiply_frame_inside pointers.stack p hit.1, hit.2⟩
  have answer := Crypto.BlsFpMul.X86_64.native_result entry (codeBase base .multiply) input
    (multiply_frame_valid (c := c) pointers.stack)
    (result.symm ▸ slot_valid (valid_layout c) _ (tracked_destination site))
    apart
    (by rw [regs.returnAddress]; exact c.canonicalResume site)
  obtain ⟨events, child⟩ := Crypto.BlsFpMul.X86_64.fragment_replay
    (off := 0) Crypto.BlsFpMul.X86_64.image_checked (by simpa using input.entry)
    (ctx.loaded .multiply) (c.codeRights .multiply)
    (Crypto.BlsFpMul.X86_64.call_grants input (multiply_grants c kind pointers)) answer.live
  exact ⟨events, _, lift_multiply child, answer, child.observes⟩

end Crypto.BlsFp2Inverse.X86_64
