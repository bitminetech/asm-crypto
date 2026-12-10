import Proofs.BlsFpPow.X86StandardPublicBasics
import Proofs.BlsFpPow.X86PublicCopy

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpPow.X86_64 (localStack static_copy_public)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

theorem one_pointers_public {s t : Cpu} (accelerated : Bool) (off size : Nat) (pc : s.rip = t.rip)
    (ls : (execute (onePointers accelerated off size) s).ms = none) (lt : (execute (onePointers accelerated off size) t).ms = none) :
    publicEvents (onePointers accelerated off size) s = publicEvents (onePointers accelerated off size) t := by
  apply pure_observe _ _ pc ls lt
  · intro op h u
    simp only [onePointers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · rfl

theorem one_copy_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) {s t : Cpu}
    (off size : Nat)
    (pcS : s.rip = base + BitVec.ofNat 64 off) (pcT : t.rip = base + BitVec.ofNat 64 off)
    (ls : s.ms = none) (lt : t.ms = none)
    (spS : s.regs.get .rsp = localStack a.cpu) (spT : t.regs.get .rsp = localStack b.cpu) :
    publicEvents (onePointers accelerated off size) s ++ publicEvents staticCopy (execute (onePointers accelerated off size) s) =
      publicEvents (onePointers accelerated off size) t ++ publicEvents staticCopy (execute (onePointers accelerated off size) t) := by
  have left := one_pointer_effect s accelerated base off size ls pcS
  have right := one_pointer_effect t accelerated base off size lt pcT
  have pc := pcS.trans pcT.symm
  have stack := spS.trans (same.local_stack.trans spT.symm)
  have copies : publicEvents staticCopy (execute (onePointers accelerated off size) s) =
      publicEvents staticCopy (execute (onePointers accelerated off size) t) := by
    exact static_copy_public left.active right.active (by rw [left.pc, right.pc, pc])
      (left.source.trans right.source.symm) (by rw [left.destination, right.destination, stack])
  rw [one_pointers_public accelerated off size pc left.active right.active, copies]

private theorem base_seed_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) {s t : Cpu}
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (spS : s.regs.get .rsp = localStack a.cpu) (spT : t.regs.get .rsp = localStack b.cpu)
    (inS : s.regs.get .rdi = (baseArea a.cpu).base) (inT : t.regs.get .rdi = (baseArea b.cpu).base) :
    baseSeedEvents s = baseSeedEvents t := by
  have left := input_pointer_effect s ls
  have right := input_pointer_effect t lt
  have stack := spS.trans (same.local_stack.trans spT.symm)
  have addr := inS.trans (same.input.trans inT.symm)
  have pointers : publicEvents inputPointers s = publicEvents inputPointers t := by
    apply pure_observe _ (by decide +kernel) pc left.active right.active
    intro op h u
    simp only [inputPointers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  have copied := moving_copy_public 6 left.active right.active (by rw [left.pc, right.pc, pc])
    (by rw [left.source, right.source, addr]) (by rw [left.destination, right.destination, stack])
  rw [baseSeedEvents, baseSeedEvents, pointers, copied]

set_option maxRecDepth 16000 in
theorem seed_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) :
    seedEvents accelerated a.cpu = seedEvents accelerated b.cpu := by
  have capS := (capture_effect a.cpu a.active).2
  have capT := (capture_effect b.cpu b.active).2
  have pcS : (captureState a.cpu).rip = base + 23#64 := by rw [capS.pc, a.pc]
  have pcT : (captureState b.cpu).rip = base + 23#64 := by rw [capT.pc, b.pc]
  have one := one_copy_public same 23 48 pcS pcT capS.active capT.active capS.stack capT.stack
  obtain ⟨_, _, _, _, _, _, oneS, _⟩ := seed_prefix_exact a
  obtain ⟨_, _, _, _, _, _, oneT, _⟩ := seed_prefix_exact b
  have stackS := (oneS.held .rsp (by decide) (by decide) (by decide)).trans capS.stack
  have stackT := (oneT.held .rsp (by decide) (by decide) (by decide)).trans capT.stack
  have inputS := (oneS.held .rdi (by decide) (by decide) (by decide)).trans capS.source
  have inputT := (oneT.held .rdi (by decide) (by decide) (by decide)).trans capT.source
  have middle : (oneSeed accelerated (captureState a.cpu)).rip = (oneSeed accelerated (captureState b.cpu)).rip := by
    rw [oneS.pc, oneT.pc, pcS, pcT]
  have last := base_seed_public same middle oneS.active oneT.active stackS stackT inputS inputT
  have constants : oneSeedEvents accelerated (captureState a.cpu) = oneSeedEvents accelerated (captureState b.cpu) := one
  rw [seedEvents, seedEvents, capture_public same, constants, last]

end Crypto.BlsFpPow.X86_64.Standard
