import Proofs.BlsG1Mul.X86ChildCounts
import Proofs.BlsG1Mul.X86ScopedAuthority
import Proofs.BlsG1Mul.X86ADXLinked
import Proofs.BlsG1Double.X86ADXTrace
import Proofs.BlsG1Add.X86ADXSerialTrace

namespace Crypto.BlsG1Mul.Standard.X86_64.ADX
open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64.Linked (LinkedReplay)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem double_child_pair {base : Val} {outerA outerB : Authority}
    (a b : Crypto.BlsG1Double.Standard.X86_64.ADX.Invocation (doubleBase base))
    (heldA : Crypto.BlsFp6Mul.X86_64.Subset a.authority outerA)
    (heldB : Crypto.BlsFp6Mul.X86_64.Subset b.authority outerB)
    (same : Crypto.BlsG1Double.Standard.X86_64.ADX.SamePublic a.cpu b.cpu) :
    ∃ outA outB events,
      LinkedReplay (family base) outerA a.cpu events outA ∧
      LinkedReplay (family base) outerB b.cpu events outB ∧
      Crypto.BlsG1Double.Standard.X86_64.ADX.SerialResult a outA ∧ Crypto.BlsG1Double.Standard.X86_64.ADX.SerialResult b outB ∧ events.length = Crypto.BlsG1Double.Standard.X86_64.ADX.traceBound := by
  obtain ⟨x,e,pa,ta,ra⟩ := Crypto.BlsG1Double.Standard.X86_64.ADX.serial a
  obtain ⟨y,f,pb,tb,rb⟩ := Crypto.BlsG1Double.Standard.X86_64.ADX.serial b
  have eq := Crypto.BlsG1Double.Standard.X86_64.ADX.transcript_public a b same ta tb
  subst f
  exact ⟨x,y,e,Crypto.BlsG1Mul.Standard.X86_64.linked_weaken heldA (embed_double pa),
    Crypto.BlsG1Mul.Standard.X86_64.linked_weaken heldB (embed_double pb),ra,rb,Crypto.BlsG1Double.Standard.X86_64.ADX.transcript_count ta⟩

theorem add_child_pair {base : Val} {outerA outerB : Authority}
    (a b : Crypto.BlsG1Add.Standard.X86_64.ADX.Invocation (addBase base))
    (heldA : Crypto.BlsFp6Mul.X86_64.Subset a.authority outerA)
    (heldB : Crypto.BlsFp6Mul.X86_64.Subset b.authority outerB)
    (same : Crypto.BlsG1Add.Standard.X86_64.ADX.SamePublic a.cpu b.cpu) :
    ∃ outA outB events,
      LinkedReplay (family base) outerA a.cpu events outA ∧
      LinkedReplay (family base) outerB b.cpu events outB ∧
      Crypto.BlsG1Add.Standard.X86_64.ADX.SerialResult a outA ∧ Crypto.BlsG1Add.Standard.X86_64.ADX.SerialResult b outB ∧ events.length = Crypto.BlsG1Add.Standard.X86_64.ADX.scalarMulTraceBound := by
  obtain ⟨x,e,pa,ta,ra⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.serial a
  obtain ⟨y,f,pb,tb,rb⟩ := Crypto.BlsG1Add.Standard.X86_64.ADX.serial b
  have eq := Crypto.BlsG1Add.Standard.X86_64.ADX.serial_public a b same ta tb
  subst f
  exact ⟨x,y,e,Crypto.BlsG1Mul.Standard.X86_64.linked_weaken heldA (embed_add pa),
    Crypto.BlsG1Mul.Standard.X86_64.linked_weaken heldB (embed_add pb),ra,rb,Crypto.BlsG1Add.Standard.X86_64.ADX.scalar_mul_transcript_count ta⟩

#print axioms double_child_pair
#print axioms add_child_pair
end Crypto.BlsG1Mul.Standard.X86_64.ADX
