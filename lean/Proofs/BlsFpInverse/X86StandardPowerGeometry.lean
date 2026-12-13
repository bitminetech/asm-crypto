import Proofs.BlsFpInverse.X86StandardPrelude

namespace Crypto.BlsFpInverse.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def powerEntry (fast : Bool) (base : Val) (s : Cpu) : Cpu := entryState fast base 0 (entered s)

theorem power_stack {fast : Bool} {base : Val} (c : Invocation fast base) :
    (powerEntry fast base c.cpu).regs.get .rsp = c.cpu.regs.get .rsp - 64#64 := by
  rw [powerEntry, (call_restores_address 0 fast base (entered c.cpu)).2, innerStack,
    (prepare c.cpu c.active).stack, BitVec.sub_sub]
  rfl

theorem power_frame {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry fast base c.cpu) = regionSlice (frame c.cpu) 0 936 := by
  unfold Crypto.BlsFpPow.X86_64.Standard.frame
  rw [power_stack c]
  change Region.mk (c.cpu.regs.get .rsp - 64#64 - 936#64) 936 =
    Region.mk (c.cpu.regs.get .rsp - 1000#64 + 0#64) 936
  congr 1
  bv_omega

theorem power_slot {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.returnArea (powerEntry fast base c.cpu) = innerReturn c.cpu := by
  unfold Crypto.BlsFpPow.X86_64.Standard.returnArea
  rw [power_stack c, ← inner_address c.cpu]
  rfl

theorem power_input {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry fast base c.cpu) = inputArea c.cpu := by
  have value := (prepare c.cpu c.active).input
  have preserved : (powerEntry fast base c.cpu).regs.get .rdi = (entered c.cpu).regs.get .rdi := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.Standard.baseArea
  rw [preserved, value]
  rfl

theorem power_output {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base c.cpu) = outputArea c.cpu := by
  have value := (prepare c.cpu c.active).output
  have preserved : (powerEntry fast base c.cpu).regs.get .rdx = (entered c.cpu).regs.get .rdx := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.Standard.outputArea
  rw [preserved, value]
  rfl

theorem power_exponent {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry fast base c.cpu) = exponentArea base := by
  have value := (prepare c.cpu c.active).exponent
  have preserved : (powerEntry fast base c.cpu).regs.get .rsi = (entered c.cpu).regs.get .rsi := by
    simp (config := {decide := true}) [powerEntry, entryState, Regs.get_set_ne]
  unfold Crypto.BlsFpPow.X86_64.Standard.exponentArea
  rw [preserved, value, c.pc]
  rfl

def powerScope (fast : Bool) (base : Val) (s : Cpu) := Crypto.BlsFpPow.X86_64.Standard.scope fast (powAt fast base) (powerEntry fast base s)

def powerAuthority {fast : Bool} {base : Val} (c : Invocation fast base) : Authority where
  readable p := c.authority.readable p ∧ (powerScope fast base c.cpu).protected p
  writable p := c.authority.writable p ∧ (powerScope fast base c.cpu).exclusive p
  executable p := c.authority.executable p ∧ (powerScope fast base c.cpu).protected p

theorem child_exclusive {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (powerScope fast base c.cpu).exclusive p) : (scope fast base c.cpu).exclusive p := by
  change (Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry fast base c.cpu)).Contains p ∨
    (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry fast base c.cpu)).Contains p at h
  rcases h with frameChild | outputChild
  · rw [power_frame c] at frameChild
    exact .inl (regionSlice_inside _ _ _ c.frame_valid (by change 0 + 936 ≤ 1000; decide) _ frameChild)
  · rw [power_output c] at outputChild
    exact .inr outputChild

theorem child_scope_parent {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (powerScope fast base c.cpu).protected p) : (scope fast base c.cpu).protected p := by
  rcases h with shared | write
  · rcases shared with wrapper | product | pool | one | exp | link | source
    · exact .inl (.inl ⟨.power, wrapper⟩)
    · have exactProduct : Crypto.BlsFpPow.X86_64.Standard.productArea fast (powAt fast base) = codeArea fast base .multiply := by
        cases fast <;> rfl
      rw [exactProduct] at product
      exact .inl (.inl ⟨.multiply, product⟩)
    · change (poolArea fast base).Contains p at pool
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
  · exact .inr (child_exclusive c p write)

theorem child_authority_parent {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority (scope fast base c.cpu) (powerAuthority c) :=
  ⟨fun p h => child_scope_parent c p h.2,
   fun p h => child_exclusive c p h.2,
   fun p h => child_scope_parent c p h.2⟩

end Crypto.BlsFpInverse.X86_64.Standard
