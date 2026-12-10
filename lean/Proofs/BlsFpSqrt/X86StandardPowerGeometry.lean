import Proofs.BlsFpSqrt.X86StandardInvocation

namespace Crypto.BlsFpSqrt.X86_64.Standard

open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside)

def powerEntry {fast : Bool} {base : Val} (c : Invocation fast base) : Cpu :=
  entryState fast base 0 (entered c.cpu)

theorem power_pc {fast : Bool} {base : Val} (c : Invocation fast base) :
    (powerEntry c).rip = powerAt fast base := rfl

theorem power_registers {fast : Bool} {base : Val} (c : Invocation fast base) :
    (powerEntry c).regs.get .rdi = (inputArea c.cpu).base ∧
    (powerEntry c).regs.get .rsi = (exponentArea base).base ∧
    (powerEntry c).regs.get .rdx = (candidateArea c.cpu).base ∧
    (powerEntry c).regs.get .rsp = c.cpu.regs.get .rsp - 160#64 ∧
    (powerEntry c).ms = none := by
  have ready := prepare c.cpu c.active
  simp (config := {decide := true}) [powerEntry, entryState, innerStack, inputArea, exponentArea,
    candidate_address, ready.input, ready.power, ready.candidate, ready.stack, ready.live,
    c.pc, Regs.get_set_ne, BitVec.sub_sub]

theorem power_input {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.baseArea (powerEntry c) = inputArea c.cpu := by
  simp [Crypto.BlsFpPow.X86_64.Standard.baseArea, inputArea, (power_registers c).1]

theorem power_exponent {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.exponentArea (powerEntry c) = exponentArea base := by
  simp [Crypto.BlsFpPow.X86_64.Standard.exponentArea, exponentArea, (power_registers c).2.1]

theorem power_output {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c) = candidateArea c.cpu := by
  simp only [Crypto.BlsFpPow.X86_64.Standard.outputArea, (power_registers c).2.2.1]
  change ⟨(candidateArea c.cpu).base, 48⟩ = candidateArea c.cpu
  rfl

theorem power_frame {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry c) = regionSlice (frame c.cpu) 0 936 := by
  simp only [Crypto.BlsFpPow.X86_64.Standard.frame, frame, regionSlice,
    Crypto.HMACSHA256.stackRegion, (power_registers c).2.2.2.1]
  congr 1
  bv_omega

def innerReturn (s : Cpu) : Region := regionSlice (frame s) 936 8

theorem inner_valid {fast : Bool} {base : Val} (c : Invocation fast base) :
    (innerReturn c.cpu).Valid := regionSlice_valid _ _ _ c.frame_valid (by change 936 + 8 ≤ 1096; decide)

theorem inner_in_frame {fast : Bool} {base : Val} (c : Invocation fast base) {p : Val}
    (h : (innerReturn c.cpu).Contains p) : (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ c.frame_valid (by change 936 + 8 ≤ 1096; decide) _ h

theorem inner_address (s : Cpu) : (innerReturn s).base = s.regs.get .rsp - 160#64 := by
  change s.regs.get .rsp - 1096#64 + 936#64 = s.regs.get .rsp - 160#64
  bv_omega

theorem power_slot {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.BlsFpPow.X86_64.Standard.returnArea (powerEntry c) = innerReturn c.cpu := by
  unfold Crypto.BlsFpPow.X86_64.Standard.returnArea
  rw [(power_registers c).2.2.2.1, ← inner_address c.cpu]
  rfl

def powerScope {fast : Bool} {base : Val} (c : Invocation fast base) :=
  Crypto.BlsFpPow.X86_64.Standard.scope fast (powerAt fast base) (powerEntry c)

theorem child_write_in_frame {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (powerScope c).exclusive p) : (frame c.cpu).Contains p := by
  change (Crypto.BlsFpPow.X86_64.Standard.frame (powerEntry c)).Contains p ∨
    (Crypto.BlsFpPow.X86_64.Standard.outputArea (powerEntry c)).Contains p at h
  rcases h with childFrame | childOutput
  · rw [power_frame c] at childFrame
    exact regionSlice_inside _ _ _ c.frame_valid (by change 0 + 936 ≤ 1096; decide) _ childFrame
  · rw [power_output c] at childOutput
    exact regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) _ childOutput

theorem product_area (fast : Bool) (base : Val) :
    Crypto.BlsFpPow.X86_64.Standard.productArea fast (powerAt fast base) = codeArea fast base .multiply := by
  cases fast <;> simp [Crypto.BlsFpPow.X86_64.Standard.productArea, codeArea, imageBase,
    imageInstructions, Crypto.BlsFpMul.X86_64.StandardCall.codeRegion,
    Crypto.BlsFpMul.X86_64.ADX.codeRegion, product_base]

theorem child_scope_parent {fast : Bool} {base : Val} (c : Invocation fast base) (p : Val)
    (h : (powerScope c).protected p) : (scope fast base c.cpu).protected p := by
  rcases h with shared | write
  · rcases shared with wrapper | product | pool | one | exp | link | source
    · exact .inl (.inl ⟨.power, wrapper⟩)
    · rw [product_area] at product
      exact .inl (.inl ⟨.multiply, product⟩)
    · exact .inl (.inr (.inr (.inr (.inl pool))))
    · exact .inl (.inr (.inr (.inl one)))
    · rw [power_exponent c] at exp
      exact .inl (.inr (.inl exp))
    · rw [power_slot c] at link
      exact .inr (.inl (inner_in_frame c link))
    · rw [power_input c] at source
      exact .inl (.inr (.inr (.inr (.inr (.inr source.1)))))
  · exact .inr (.inl (child_write_in_frame c p write))

def childAuthority (parent : Authority) (scope : BorrowScope) : Authority where
  readable p := parent.readable p ∧ scope.protected p
  writable p := parent.writable p ∧ scope.exclusive p
  executable p := parent.executable p ∧ scope.protected p

def powerAuthority {fast : Bool} {base : Val} (c : Invocation fast base) : Authority :=
  childAuthority c.authority (powerScope c)

theorem child_authority_parent {fast : Bool} {base : Val} (c : Invocation fast base) :
    Crypto.HMACSHA256.X86_64.ScopedAuthority (scope fast base c.cpu) (powerAuthority c) :=
  ⟨fun p h => child_scope_parent c p h.2,
   fun p h => .inl (child_write_in_frame c p h.2),
   fun p h => child_scope_parent c p h.2⟩

end Crypto.BlsFpSqrt.X86_64.Standard
