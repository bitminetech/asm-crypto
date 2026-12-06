import Proofs.BlsFpSqrt.X86Prelude
import Proofs.BlsFp2SignBit.X86Linked

namespace Crypto.BlsFpSqrt.X86_64

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.BlsFp2SignBit.X86_64 (childAuthority)

def powerEntry (base : Val) (s : Cpu) : Cpu := entryState base 0 (entered s)

theorem power_stack {base : Val} (c : Invocation base) :
    (powerEntry base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 160#64 := by
  rw [powerEntry, (call_restores_address 0 base (entered c.cpu)).2, innerStack,
    (prepare c.cpu c.active).stack, BitVec.sub_sub]
  rfl

theorem power_frame {base : Val} (c : Invocation base) :
    Crypto.BlsFpPow.X86_64.frame (powerEntry base c.cpu) = regionSlice (frame c.cpu) 0 936 := by
  unfold Crypto.BlsFpPow.X86_64.frame
  rw [power_stack c]
  change Region.mk (c.cpu.regs.get .rsp - 160#64 - 936#64) 936 =
    Region.mk (c.cpu.regs.get .rsp - 1096#64 + 0#64) 936
  congr 1
  bv_omega

theorem power_slot {base : Val} (c : Invocation base) :
    Crypto.BlsFpPow.X86_64.returnArea (powerEntry base c.cpu) = innerReturn c.cpu := by
  unfold Crypto.BlsFpPow.X86_64.returnArea
  rw [power_stack c, ← inner_address c.cpu]
  rfl

theorem power_input {base : Val} (c : Invocation base) :
    Crypto.BlsFpPow.X86_64.baseArea (powerEntry base c.cpu) = inputArea c.cpu := by
  have value := (prepare c.cpu c.active).input
  have preserved : (powerEntry base c.cpu).regs.get .rsi = (entered c.cpu).regs.get .rsi := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.baseArea
  rw [preserved, value]
  rfl

theorem power_output {base : Val} (c : Invocation base) :
    Crypto.BlsFpPow.X86_64.outputArea (powerEntry base c.cpu) = candidateArea c.cpu := by
  have value := (prepare c.cpu c.active).candidate
  have preserved : (powerEntry base c.cpu).regs.get .rdi = (entered c.cpu).regs.get .rdi := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.outputArea
  rw [preserved, value]
  rfl

theorem power_exponent {base : Val} (c : Invocation base) :
    Crypto.BlsFpPow.X86_64.exponentArea (powerEntry base c.cpu) = exponentArea base := by
  have value := (prepare c.cpu c.active).power
  have preserved : (powerEntry base c.cpu).regs.get .rdx = (entered c.cpu).regs.get .rdx := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.exponentArea
  rw [preserved, value, c.pc]
  rfl

def powerScope (base : Val) (s : Cpu) := Crypto.BlsFpPow.X86_64.scope (powerAt base) (powerEntry base s)

def powerAuthority {base : Val} (c : Invocation base) : Authority := childAuthority c.authority (powerScope base c.cpu)

theorem child_write_in_frame {base : Val} (c : Invocation base) (p : Val)
    (h : (powerScope base c.cpu).exclusive p) : (frame c.cpu).Contains p := by
  change (Crypto.BlsFpPow.X86_64.frame (powerEntry base c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.X86_64.outputArea (powerEntry base c.cpu)).Contains p at h
  rcases h with frameChild | outputChild
  · rw [power_frame c] at frameChild
    exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 936 ≤ 1096; decide) _ frameChild
  · rw [power_output c] at outputChild
    exact regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) _ outputChild

theorem child_scope_parent {base : Val} (c : Invocation base) (p : Val)
    (h : (powerScope base c.cpu).protected p) : (scope base c.cpu).protected p := by
  rcases h with shared | write
  · rcases shared with wrapper | product | pool | one | exp | link | source
    · exact .inl (.inl ⟨.power, wrapper⟩)
    · rw [Crypto.BlsFpPow.X86_64.productArea, product_base] at product
      exact .inl (.inl ⟨.multiply, product⟩)
    · rw [Crypto.BlsFpPow.X86_64.poolArea, product_base] at pool
      exact .inl (.inr (.inr (.inr (.inl pool))))
    · exact .inl (.inr (.inr (.inl one)))
    · rw [power_exponent c] at exp
      exact .inl (.inr (.inl exp))
    · rw [power_slot c] at link
      exact .inr (.inl (inner_in_frame c link))
    · rw [power_input c] at source
      by_cases writable : (outputArea c.cpu).Contains p
      · exact .inr (.inr writable)
      · exact .inl (.inr (.inr (.inr (.inr (.inr ⟨source.1, writable⟩)))))
  · exact .inr (.inl (child_write_in_frame c p write))

theorem child_authority_parent {base : Val} (c : Invocation base) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority (scope base c.cpu) (powerAuthority c) :=
  ⟨fun p h => child_scope_parent c p h.2,
   fun p h => .inl (child_write_in_frame c p h.2),
   fun p h => child_scope_parent c p h.2⟩

end Crypto.BlsFpSqrt.X86_64
