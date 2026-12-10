import Proofs.BlsG1Mul.X86StandardChildAuthority

namespace Crypto.BlsG1Mul.Standard.X86_64
open X86
open Crypto.BlsG1Double (pointRegion)
set_option maxRecDepth 18000
set_option maxHeartbeats 5000000

theorem double_source_held (base : Val) (s : Cpu) (p : Val)
    (hit : (pointRegion (Crypto.BlsG1Double.Standard.X86_64.layout s).source).Contains p) :
    (Crypto.BlsG1Double.Standard.X86_64.scopeAt base s).protected p := by
  by_cases dest : (pointRegion (Crypto.BlsG1Double.Standard.X86_64.layout s).destination).Contains p
  · exact Or.inr (Or.inl dest)
  · exact Or.inl (Or.inr (Or.inr (Or.inr ⟨hit,dest⟩)))

theorem add_source_held (base : Val) (s : Cpu) (second : Bool) (p : Val)
    (hit : (pointRegion (Crypto.BlsG1Add.source (Crypto.BlsG1Add.X86_64.layout s) second)).Contains p) :
    (Crypto.BlsG1Add.Standard.X86_64.scopeAt base s).protected p := by
  by_cases dest : (pointRegion (Crypto.BlsG1Add.X86_64.layout s).destination).Contains p
  · exact Or.inr (Or.inl dest)
  · exact Or.inl (Or.inr (Or.inr (Or.inr (Or.inr ⟨⟨second,hit⟩,dest⟩))))

theorem double_stack_held (base : Val) (s : Cpu) (p : Val)
    (hit : (Crypto.BlsG1Double.Standard.X86_64.stackRegion s).Contains p) : (Crypto.BlsG1Double.Standard.X86_64.scopeAt base s).exclusive p := Or.inr hit

theorem add_stack_held (base : Val) (s : Cpu) (p : Val)
    (hit : (Crypto.BlsG1Add.Standard.X86_64.stackRegion s).Contains p) : (Crypto.BlsG1Add.Standard.X86_64.scopeAt base s).exclusive p := Or.inr hit

theorem double_output_held (base : Val) (s : Cpu) (p : Val)
    (hit : (pointRegion (Crypto.BlsG1Double.Standard.X86_64.layout s).destination).Contains p) : (Crypto.BlsG1Double.Standard.X86_64.scopeAt base s).exclusive p := Or.inl hit

theorem add_output_held (base : Val) (s : Cpu) (p : Val)
    (hit : (pointRegion (Crypto.BlsG1Add.X86_64.layout s).destination).Contains p) : (Crypto.BlsG1Add.Standard.X86_64.scopeAt base s).exclusive p := Or.inl hit

#print axioms double_source_held
#print axioms add_source_held
#print axioms double_stack_held
#print axioms add_stack_held
#print axioms double_output_held
#print axioms add_output_held
end Crypto.BlsG1Mul.Standard.X86_64
