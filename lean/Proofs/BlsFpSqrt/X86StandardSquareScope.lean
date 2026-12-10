import Proofs.BlsFpSqrt.X86StandardResult
namespace Crypto.BlsFpSqrt.X86_64.Standard
set_option maxRecDepth 16000
open X86 Crypto.Baseline
open Crypto.HMACSHA256 (regionSlice_inside)
open Crypto.HMACSHA256.X86_64 (ScopedAuthority)

theorem square_scope_parent {base : Val} {c : Invocation false base} {s : Cpu} (p : Powered c s) (x : Val)
    (h : (Crypto.BlsFpMul.X86_64.StandardCall.callScope (multiplyAt false base) (squareEntry false base s)).protected x) :
    (scope false base c.cpu).protected x := by
  rcases h with shared | owned
  · rcases shared with code | pool | link | source
    · exact .inl (.inl ⟨.multiply, code⟩)
    · exact .inl (.inr (.inr (.inr (.inl (standard_pool base ▸ pool)))))
    · exact .inr (.inl (inner_in_frame c (square_slot p ▸ link)))
    · rcases source.1 with lhs | rhs
      · exact .inr (.inl (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) x (square_left p ▸ lhs)))
      · exact .inr (.inl (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) x (square_right p ▸ rhs)))
  · exact .inr (.inl (square_child_exclusive p x owned))

theorem square_authority_parent {base : Val} {c : Invocation false base} {s : Cpu} (p : Powered c s) :
    ScopedAuthority (scope false base c.cpu) (squareAuthority c s) :=
  ⟨fun x h => square_scope_parent p x h.2,
    fun x h => .inl (square_child_exclusive p x h.2),
    fun x h => square_scope_parent p x h.2⟩

theorem square_adx_scope_parent {base : Val} {c : Invocation true base} {s : Cpu} (p : Powered c s) (x : Val)
    (h : (Crypto.BlsFpMul.X86_64.ADX.callScope (multiplyAt true base) (squareEntry true base s)).protected x) :
    (scope true base c.cpu).protected x := by
  rcases h with shared | owned
  · rcases shared with code | pool | link | source
    · exact .inl (.inl ⟨.multiply, code⟩)
    · exact .inl (.inr (.inr (.inr (.inl (adx_pool base ▸ pool)))))
    · exact .inr (.inl (inner_in_frame c (adx_square_slot p ▸ link)))
    · rcases source.1 with lhs | rhs
      · exact .inr (.inl (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) x (adx_square_left p ▸ lhs)))
      · exact .inr (.inl (regionSlice_inside _ _ _ c.frame_valid (by change 944 + 48 ≤ 1096; decide) x (adx_square_right p ▸ rhs)))
  · exact .inr (.inl (square_adx_child_exclusive p x owned))

theorem square_adx_authority_parent {base : Val} {c : Invocation true base} {s : Cpu} (p : Powered c s) :
    ScopedAuthority (scope true base c.cpu) (squareADXAuthority c s) :=
  ⟨fun x h => square_adx_scope_parent p x h.2,
    fun x h => .inl (square_adx_child_exclusive p x h.2),
    fun x h => square_adx_scope_parent p x h.2⟩

end Crypto.BlsFpSqrt.X86_64.Standard
