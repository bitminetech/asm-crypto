import Proofs.BlsFpPow.X86PublicCopy

namespace Crypto.BlsFpPow.X86_64

open X86
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (localAccesses)
open Crypto.X25519.Mul.X86_64 (publicEvents pure_observe)

theorem one_pointers_public {s t : Cpu} (off size : Nat) (pc : s.rip = t.rip)
    (ls : (execute (onePointers off size) s).ms = none) (lt : (execute (onePointers off size) t).ms = none) :
    publicEvents (onePointers off size) s = publicEvents (onePointers off size) t := by
  apply pure_observe _ _ pc ls lt
  · intro op h u
    simp only [onePointers, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl <;> rfl
  · rfl

theorem one_copy_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (off size : Nat) (fits : off + 7 ≤ x86OneDelta)
    (pcS : s.rip = base + BitVec.ofNat 64 off) (pcT : t.rip = base + BitVec.ofNat 64 off)
    (ls : s.ms = none) (lt : t.ms = none)
    (spS : s.regs.get .rsp = localStack a.cpu) (spT : t.regs.get .rsp = localStack b.cpu) :
    publicEvents (onePointers off size) s ++ publicEvents staticCopy (execute (onePointers off size) s) =
      publicEvents (onePointers off size) t ++ publicEvents staticCopy (execute (onePointers off size) t) := by
  have left := one_pointer_effect s base off size ls pcS fits
  have right := one_pointer_effect t base off size lt pcT fits
  have pc := pcS.trans pcT.symm
  have stack := spS.trans (same.local_stack.trans spT.symm)
  rw [one_pointers_public off size pc left.active right.active,
    static_copy_public left.active right.active (by rw [left.pc, right.pc, pc])
      (left.source.trans right.source.symm) (by rw [left.destination, right.destination, stack])]

private theorem base_seed_public {base : Val} {a b : Invocation base} (same : SamePublic a b) {s t : Cpu}
    (pc : s.rip = t.rip) (ls : s.ms = none) (lt : t.ms = none)
    (spS : s.regs.get .rsp = localStack a.cpu) (spT : t.regs.get .rsp = localStack b.cpu)
    (inS : s.regs.get .rsi = (baseArea a.cpu).base) (inT : t.regs.get .rsi = (baseArea b.cpu).base) :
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
theorem seed_public {base : Val} {a b : Invocation base} (same : SamePublic a b) :
    seedEvents a.cpu = seedEvents b.cpu := by
  have capS := (capture_effect a.cpu a.active).2
  have capT := (capture_effect b.cpu b.active).2
  have pcS : (captureState a.cpu).rip = base + 23#64 := by rw [capS.pc, a.pc]
  have pcT : (captureState b.cpu).rip = base + 23#64 := by rw [capT.pc, b.pc]
  have one := one_copy_public same 23 48 (by decide) pcS pcT capS.active capT.active capS.stack capT.stack
  obtain ⟨_, _, _, _, _, _, oneS, _⟩ := seed_prefix_exact a
  obtain ⟨_, _, _, _, _, _, oneT, _⟩ := seed_prefix_exact b
  have stackS := (oneS.held .rsp (by decide) (by decide) (by decide)).trans capS.stack
  have stackT := (oneT.held .rsp (by decide) (by decide) (by decide)).trans capT.stack
  have inputS := (oneS.held .rsi (by decide) (by decide) (by decide)).trans capS.source
  have inputT := (oneT.held .rsi (by decide) (by decide) (by decide)).trans capT.source
  have middle : (oneSeed (captureState a.cpu)).rip = (oneSeed (captureState b.cpu)).rip := by
    rw [oneS.pc, oneT.pc, pcS, pcT]
  have last := base_seed_public same middle oneS.active oneT.active stackS stackT inputS inputT
  have constants : oneSeedEvents (captureState a.cpu) = oneSeedEvents (captureState b.cpu) := one
  rw [seedEvents, seedEvents, capture_public same, constants, last]

end Crypto.BlsFpPow.X86_64
