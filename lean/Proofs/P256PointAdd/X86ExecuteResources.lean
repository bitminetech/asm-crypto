import Proofs.P256PointAdd.X86ResourceStep

namespace Crypto.P256.PointAdd.X86_64

open EthLib.Cryptography.Secp256r1 (Montgomery)

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.ModMul (referenceValue)
open Crypto.P256.PointLoad.ARM64 (FieldOp)
open Crypto.ChaCha20.X86_64 (execute)

set_option maxRecDepth 18000
set_option maxHeartbeats 9500000

def follows : List CallIndex → Nat → Nat → Bool
  | [], start, finish => start == finish
  | i :: rest, start, finish => start == argumentOffset i && follows rest (linkOffset i) finish

private theorem reduced (kind : FieldOp) (left right : Nat) : evalResidue kind left right < prime := by
  cases kind with
  | add => exact Nat.mod_lt _ (by decide +kernel)
  | sub => exact Nat.mod_lt _ (by decide +kernel)
  | mul =>
    unfold evalResidue referenceValue
    apply Int.ofNat_lt.mp
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide +kernel))]
    exact Int.emod_lt_of_pos _ (by decide +kernel)

theorem derive_arithmetic_grants {base : Val} {rights : Authority} (indices : List CallIndex) {slots : List Slot}
    {s : Cpu} {start finish : Nat}
    (pc : s.rip = base + BitVec.ofNat 64 start) (live : s.ms = none)
    (control : follows indices start finish = true) (work : Resources base rights s)
    (ready : readsInitialized slots (indices.map operation) = true)
    (canonical : ∀ j ∈ slots, values s j < prime) :
    ArithmeticGrants base rights indices s := by
  induction indices generalizing s slots start with
  | nil => trivial
  | cons i remaining ih =>
    have shape : start = argumentOffset i ∧ follows remaining (linkOffset i) finish = true := by
      simpa [follows] using control
    have site : s.rip = base + BitVec.ofNat 64 (argumentOffset i) := shape.1 ▸ pc
    have readyStep := ready
    simp only [List.map_cons, readsInitialized, Bool.and_eq_true, decide_eq_true_eq] at readyStep
    rcases readyStep with ⟨⟨⟨srcA, srcB⟩, _⟩, tailReady⟩
    have grant := start_call site live work (canonical _ srcA) (canonical _ srcB)
    have entry := entered_effect base i s live site grant.target
    obtain ⟨argsEvents, args⟩ := argument_replay i site grant.parentImage grant.parentExec live
    have prepared := prepare (operation i) s live
    obtain ⟨branch, bodyEvents, words, body, effect, futurePC⟩ :=
      linked_field_call i site live grant.target grant.returns grant.parentImage
        grant.childImage grant.childExec grant.childData grant.operands
    have head := (parent_linked args).append (call_linked i prepared.live branch grant.call)
    have run := head.append (field_linked (base := base) (op := (operation i).kind) body)
    have next := resources_after work grant entry run effect
    have canonicalNext : ∀ j ∈ (operation i).dst :: slots, values (performed i s) j < prime := by
      intro j present
      rw [field_step entry work.geometry grant.childStack grant.operands grant.returns grant.modulus effect]
      unfold step
      by_cases hit : j = (operation i).dst
      · subst j
        rw [Function.update_self]
        exact reduced _ _ _
      · rw [Function.update_of_ne hit]
        exact canonical j ((List.mem_cons.mp present).resolve_left hit)
    exact ⟨grant, ih futurePC effect.live shape.2 next tailReady canonicalNext⟩

theorem derive_point_grants {base : Val} {rights : Authority} (s : Cpu) (first second : Point Montgomery)
    (pc : s.rip = base + 271#64) (live : s.ms = none) (work : Resources base rights s)
    (firstX : values s 0 = first.x.raw.val) (firstY : values s 1 = first.y.raw.val)
    (firstZ : values s 2 = first.z.raw.val) (secondX : values s 3 = second.x.raw.val)
    (secondY : values s 4 = second.y.raw.val) (secondZ : values s 5 = second.z.raw.val)
    (b : values s 14 = coefficient.raw.val) :
    ArithmeticGrants base rights (List.finRange 43) s := by
  have control : follows (List.finRange 43) 271 1441 = true := by decide +kernel
  have operations : (List.finRange 43).map operation = schedule := by decide +kernel
  have ready : readsInitialized inputs ((List.finRange 43).map operation) = true := by
    rw [operations]
    exact all_reads_initialized
  have canonical : ∀ j ∈ inputs, values s j < prime := by
    intro j present
    simp only [inputs, List.mem_cons, List.not_mem_nil, or_false] at present
    rcases present with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [firstX]; exact first.x.lt
    · rw [firstY]; exact first.y.lt
    · rw [firstZ]; exact first.z.lt
    · rw [secondX]; exact second.x.lt
    · rw [secondY]; exact second.y.lt
    · rw [secondZ]; exact second.z.lt
    · rw [b]; exact coefficient.lt
  exact derive_arithmetic_grants (List.finRange 43)
    (show s.rip = base + BitVec.ofNat 64 271 from pc) live control work ready canonical

end Crypto.P256.PointAdd.X86_64
