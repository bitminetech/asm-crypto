import Proofs.BlsAggregate.X86Parse
import Proofs.BlsAggregate.X86LaunchTrace
import Proofs.BlsAggregate.X86RotationPath

set_option maxRecDepth 23000
set_option maxHeartbeats 3800000
namespace Crypto.BlsAggregate.X86_64

open X86 Crypto.Baseline
open Crypto.BlsG2Uncompress.X86_64 (Serial CallerResources CallerPublic serial_paired)
open EthLib.Cryptography.Bls (G2 BLSSignature)

variable {o b s t : Cpu} {i : Nat} {p : G2} {k : BLSSignature}
  {fast : Bool} {base : Val} {a d : Authority}

theorem Parsing.returns (v : Placed o) (r : Parsing o i k p s)
    {e} (z : Serial fast base a s e t) : Decompressed o i k p t :=
  r.finish v z.result (fun x stk dst => z.run.keeps_unwritable x (fun h => h.2.elim stk dst))

theorem parse_children (v : Placed o) (w : Placed b)
    (stack : o.regs.get .rsp = b.regs.get .rsp) (layout : header o = header b)
    (l : Parsing o i k p s) (r : Parsing b i k p t)
    (one : CallerResources fast base a s) (two : CallerResources fast base d t) :
    ∃ x y e, e.length ≤ BlsG2Uncompress.X86_64.instructionBound fast ∧
      Serial fast base a s e x ∧ Serial fast base d t e y ∧
      Decompressed o i k p x ∧ Decompressed b i k p y := by
  have eq : layoutAt o = layoutAt b := by rw [layoutAt,layoutAt,stack]
  have pub : CallerPublic s t := by
    constructor
    · rw [l.regs.stack,r.regs.stack,eq]
    · rw [l.source,r.source,layout]
    · rw [l.dest,r.dest,eq]
    · rw [l.bytes,r.bytes]
  obtain ⟨e,x,y,n,ax,by'⟩ := serial_paired one two pub
  exact ⟨x,y,e,n,ax,by',l.returns v ax,r.returns w by'⟩

#print axioms Parsing.returns
#print axioms parse_children

end Crypto.BlsAggregate.X86_64
