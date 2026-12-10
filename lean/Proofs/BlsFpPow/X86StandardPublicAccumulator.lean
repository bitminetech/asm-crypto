import Proofs.BlsFpPow.X86StandardPublicSeed
import Proofs.BlsFpPow.X86StandardPublicControl

namespace Crypto.BlsFpPow.X86_64.Standard

open X86
open Crypto.BlsFpPow.X86_64 (leading_pointers leading_args_public)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.X25519.Mul.X86_64 (publicEvents)

theorem zero_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) {s t : Cpu}
    (left : TableFrame a s) (right : TableFrame b t)
    (pcS : s.rip = base + BitVec.ofNat 64 257) (pcT : t.rip = base + BitVec.ofNat 64 257) :
    zeroEvents accelerated s = zeroEvents accelerated t := by
  have seed := one_copy_public same 257 0 pcS pcT left.active right.active left.stack right.stack
  have first := one_pointer_effect s accelerated base 257 0 left.active pcS
  have second := one_pointer_effect t accelerated base 257 0 right.active pcT
  have skipPC :
      (execute staticCopy (execute (onePointers accelerated 257 0) s)).rip =
        (execute staticCopy (execute (onePointers accelerated 257 0) t)).rip := by
    rw [static_copy_pc _ first.active, static_copy_pc _ second.active, first.pc, second.pc, pcS, pcT]
  have jump :
      publicEvents [skipRounds] (execute staticCopy (execute (onePointers accelerated 257 0) s)) =
        publicEvents [skipRounds] (execute staticCopy (execute (onePointers accelerated 257 0) t)) := by
    change [( (execute staticCopy (execute (onePointers accelerated 257 0) s)).rip, skipRounds, [])] =
      [( (execute staticCopy (execute (onePointers accelerated 257 0) t)).rip, skipRounds, [])]
    rw [skipPC]
  simp only [zeroEvents]
  rw [seed, jump]

theorem leading_public {accelerated : Bool} {base : Val} {a b : Invocation accelerated base} (same : SamePublic a b) {s t : Cpu} (i : Fin 16)
    (left : TableFrame a s) (right : TableFrame b t) (pc : s.rip = t.rip)
    (digitS : s.regs.get .rax = BitVec.ofNat 64 i.val) (digitT : t.regs.get .rax = BitVec.ofNat 64 i.val) :
    leadingEvents s = leadingEvents t := by
  have u := leading_pointers s i left.active digitS
  have v := leading_pointers t i right.active digitT
  have stack := left.stack.trans (same.local_stack.trans right.stack.symm)
  have before := leading_args_public pc u.active v.active
  have copy := moving_copy_public 6 u.active v.active (by rw [u.pc, v.pc, pc])
    (by rw [u.source, v.source, stack]) (by rw [u.destination, v.destination, stack])
  rw [leadingEvents, leadingEvents, before, copy]

theorem zero_count (accelerated : Bool) (s : Cpu) : (zeroEvents accelerated s).length = 15 := by
  simp only [zeroEvents, List.length_append, observation_count]
  cases accelerated <;> decide +kernel

theorem leading_count (s : Cpu) : (leadingEvents s).length = 28 := by
  simp only [leadingEvents, List.length_append, observation_count]
  decide +kernel

end Crypto.BlsFpPow.X86_64.Standard
