import Proofs.BlsG1InSubgroup.RISCVScalarPhase

namespace Crypto.BlsG1InSubgroup.RISCV64

open Crypto.RISCV64 (CPU)
open Crypto.Baseline (Region)
open Crypto.BlsG1Mul.Standard.RISCV64
  (EntryResources EntryLiteral EntryChildCode ImageGrants imagesAt entryLiteral addBase)
open Crypto.RISCV64.Linked (Loaded)
open Crypto.BlsG1Add.Standard.RISCV64 (WriteWindow extent poolRegion oneRegion)
open Crypto.P256.PointLoad.ARM64 (Readable)
open Crypto.BlsG1Double (pointRegion)

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

structure ScalarStackContext (original s : CPU) : Prop where
  position : s.reg 2#5 = original.reg 2#5 - 448#64
  read : ∀ p, (fullStack original).Contains p → s.mem.canRead p 1 = true
  write : ∀ p, (fullStack original).Contains p → s.mem.canWrite p 1 = true
  windows : WriteWindow (fullStack original) s.mem
  aligned : (original.reg 2#5).toNat % 16 = 0
  valid : (fullStack original).Valid
  input : Readable s.mem (pointRegion (s.reg 9#5))
  inputApart : (pointRegion (s.reg 9#5)).Disjoint (fullStack original)
  inputAligned : (s.reg 9#5).toNat % 8 = 0

theorem scalar_resources_of_geometry {base : Crypto.RISCV64.Addr} {original s child : CPU} {again : Bool}
    (launch : ScalarEntry again base s child)
    (stack : ScalarStackContext original s)
    (codeAligned : base.toNat % 8 = 0)
    (scalarRead : Readable s.mem (scalarLiteral base))
    (scalarApart : (fullStack original).Disjoint (scalarLiteral base))
    (loaded : Loaded (imagesAt child) s.mem) (grants : ImageGrants child child)
    (literal : EntryLiteral child) (children : EntryChildCode child)
    (literalApart : (fullStack original).Disjoint (entryLiteral child))
    (poolApart : ∀ op, (fullStack original).Disjoint
      (poolRegion ({child with pc := addBase child.pc} : CPU) op))
    (oneApart : (fullStack original).Disjoint (oneRegion ({child with pc := addBase child.pc} : CPU)))
    (codeApart : ∀ r, (fullStack original).Disjoint (extent ({child with pc := addBase child.pc} : CPU) r)) :
    EntryResources child := by
  have rd : ∀ p, (fullStack original).Contains p → child.mem.canRead p 1 = true :=
    fun p h => launch.memory.symm ▸ stack.read p h
  have wr : ∀ p, (fullStack original).Contains p → child.mem.canWrite p 1 = true :=
    fun p h => launch.memory.symm ▸ stack.write p h
  have windows : WriteWindow (fullStack original) child.mem := launch.memory.symm ▸ stack.windows
  have alignment := scalar_entry_alignment stack.position launch stack.aligned stack.inputAligned (by omega)
  have scalar : Readable child.mem (scalarLiteral base) := launch.memory.symm ▸ scalarRead
  have input : Readable child.mem (pointRegion (s.reg 9#5)) := launch.memory.symm ▸ stack.input
  have resources := scalar_input_resources stack.position launch stack.valid rd input stack.inputApart scalar
    scalarApart stack.aligned stack.inputAligned codeAligned
  have output := scalar_output_resources stack.position launch stack.valid rd wr windows alignment.2.2.1
    literalApart poolApart oneApart codeApart
  exact ⟨launch.memory.symm ▸ loaded, grants,
    (scalar_stack_bookkeeping stack.position launch stack.valid rd wr).1,
    alignment.1, alignment.2.2.2, resources, literal, output, children⟩

#print axioms scalar_resources_of_geometry

end Crypto.BlsG1InSubgroup.RISCV64
