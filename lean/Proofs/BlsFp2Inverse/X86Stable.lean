import Proofs.BlsFp2Inverse.X86InverseStage
import Proofs.BlsFpInverse.X86StandardPowerMemory

namespace Crypto.BlsFp2Inverse.X86_64

open X86 Crypto.Baseline

variable {fast : Bool}
open Crypto.X86_64 (Event)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsFpInverse.X86_64.Standard (limbs_kept)
open Crypto.BlsFpMul.X86_64 (modulusWords constantWord readLimbs)
open Crypto.P256.ModPow.X86_64 (read_word_of_agreement)

theorem initial_context {base : Val} (c : Invocation fast base) : CallContext c c.cpu :=
  ⟨c.loadedCode, c.exponentMatch, c.oneMatch, c.poolMatch, c.inverseMatch, c.addMatch, c.negMatch⟩

theorem keep_constant {base : Val} {c : Invocation fast base} {s t : Cpu} {events : List Event}
    (path : LinkedReplay (family fast base) c.authority s events t) (p : Val) (constant : constants fast base p) :
    t.mem.read p = s.mem.read p :=
  path.keeps_unwritable p (fun writable => c.noConstantsWrite p (c.permissions.write p writable) constant)

def mulPoolOffset (fast : Bool) :=
  if fast then Crypto.BlsFpMul.Standard.x86ADXModulusOffset else Crypto.BlsFpMul.Standard.x86ModulusOffset

theorem pool_base (fast : Bool) (base : Val) :
    (pool fast base).base = codeBase fast base .multiply + BitVec.ofNat 64 (mulPoolOffset fast) := by
  have address := nested_product_address fast base
  change _ = codeBase fast base .multiply at address
  rw [← address]
  cases fast <;> rfl

theorem keep_context {base : Val} {c : Invocation fast base} {s t : Cpu} {events : List Event}
    (first : CallContext c s) (path : LinkedReplay (family fast base) c.authority s events t) :
    CallContext c t := by
  refine ⟨fun i => path.keeps_code ⟨(c.codeRights i).code, (c.codeRights i).separate⟩ (first.loaded i),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [limbs_kept _ _ _ c.readExponent.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inl h))]
    exact first.exponent
  · rw [limbs_kept _ _ _ c.readOne.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inr (.inl h)))]
    exact first.one
  · exact (limbs_kept _ _ _ c.readPool.extent (by cases fast <;> first | change 48 ≤ 56; decide | change 48 + 8 ≤ 56; decide)
      (fun p h => keep_constant path p (.inr (.inr (.inl h))))).trans first.modulus
  · exact (read_word_of_agreement s.mem t.mem (pool fast base) c.readPool.extent
      (fun p h => keep_constant path p (.inr (.inr (.inl h)))) 48
      (by cases fast <;> first | change 48 ≤ 56; decide | change 48 + 8 ≤ 56; decide)).trans first.inverse
  · exact (limbs_kept _ _ _ c.readAddPool.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inr (.inr (.inr (.inl h)))))).trans first.addPool
  · exact (limbs_kept _ _ _ c.readNegPool.extent (by change 48 ≤ 48; decide)
      (fun p h => keep_constant path p (.inr (.inr (.inr (.inr h)))))).trans first.negPool

end Crypto.BlsFp2Inverse.X86_64
