import Proofs.BlsFp12Inverse.Flow

namespace Crypto.BlsFp12Inverse

def supportedCall (site : Site) : Bool :=
  match site.operation with
  | .inverse _ => site == ⟨.scratch 1, .inverse (.scratch 0)⟩
  | _ => site.disjoint

structure Ready (l : Layout) (m : Arm64.Memory) (op : Operation) : Prop where
  first : (coefficients l m op.first.group op.first.index).canonical
  second : ∀ b, op.second = some b → (coefficients l m b.group b.index).canonical

theorem Ready.of_initialized {l : Layout} {m : Arm64.Memory} {written : List Destination} {op : Operation}
    (canonical : CanonicalMemory l m written) (first : op.first.initialized written = true)
    (second : op.second.all (Operand.initialized written) = true) : Ready l m op :=
  ⟨canonical.ready op.first first, fun b present =>
    canonical.ready b (by simpa only [present, Option.all_some] using second)⟩

end Crypto.BlsFp12Inverse
