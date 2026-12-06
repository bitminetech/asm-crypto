import Proofs.BlsFp2Inverse.X86InverseStage

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpInverse.X86_64 (limbs_kept)
open Crypto.BlsFpMul.X86_64 (modulusWords constantWord readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

theorem initial_context {base : Val} (c : Invocation base) : CallContext c c.cpu :=
  ⟨c.loadedCode, c.exponentMatch, c.oneMatch, c.poolMatch, c.inverseMatch⟩

theorem keep_constant {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (family base) c.authority s events t) (p : Val) (constant : constants base p) :
    t.mem.read p = s.mem.read p :=
  path.keeps_unwritable p (fun writable => c.noConstantsWrite p (c.permissions.write p writable) constant)

theorem pool_base (base : Val) :
    (pool base).base = Crypto.BlsFpMul.X86_64.modulusAddress (codeBase base .multiply) := by
  unfold pool Crypto.BlsFpInverse.X86_64.poolArea Crypto.BlsFpMul.X86_64.poolRegion
  change Crypto.BlsFpInverse.X86_64.multiplyAt (inverseAt base) + _ = _
  rw [nested_product_address]
  rfl

theorem keep_context {base : Val} {c : Invocation base} {s t : Cpu} {events : List Event}
    (first : CallContext c s) (path : LinkedReplay (family base) c.authority s events t) :
    CallContext c t := by
  refine ⟨fun i => path.keeps_code ⟨(c.codeRights i).code, (c.codeRights i).separate⟩ (first.loaded i),
    ?_, ?_, ?_, ?_⟩
  · rw [limbs_kept _ _ _ c.readExponent.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inl h))]
    exact first.exponent
  · rw [limbs_kept _ _ _ c.readOne.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inr (.inl h)))]
    exact first.one
  · have stable := limbs_kept s.mem t.mem (pool base) c.readPool.extent (by change 48 ≤ 56; decide)
      (fun p h => keep_constant path p (.inr (.inr h)))
    rw [pool_base] at stable
    change modulusWords t (codeBase base .multiply) = modulusWords s (codeBase base .multiply) at stable
    exact stable.trans first.pool
  · have same := read_word_of_agreement s.mem t.mem (pool base) c.readPool.extent
      (fun p h => keep_constant path p (.inr (.inr h))) 48 (by change 48 + 8 ≤ 56; decide)
    rw [pool_base] at same
    unfold Crypto.BlsFpMul.X86_64.modulusAddress at same
    rw [BitVec.add_assoc, ← BitVec.ofNat_add] at same
    exact same.trans first.inverse

end Crypto.BlsFp2Inverse.X86_64
