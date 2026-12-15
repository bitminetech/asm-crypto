import Proofs.Secp256k1PointMul.X86ChildInvocation

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.P256.PointLoad.X86_64 (Writable)
open Crypto.Poly1305.X86_64 (CodeAuthority)

set_option maxRecDepth 18000

def writesIn (a : Authority) (spill output : Region) : Authority :=
  {a with writable := fun p => a.writable p ∧ (spill.Contains p ∨ output.Contains p)}

private theorem spill_write {a : Authority} {spill output : Region} (w : Writable a spill) :
    Writable (writesIn a spill output) spill :=
  ⟨w.valid, fun p h => ⟨(w.grant p h).1, (w.grant p h).2, Or.inl h⟩⟩

private theorem output_write {a : Authority} {spill output : Region} (w : Writable a output) :
    Writable (writesIn a spill output) output :=
  ⟨w.valid, fun p h => ⟨(w.grant p h).1, (w.grant p h).2, Or.inr h⟩⟩

private theorem code_kept {a : Authority} {spill output : Region} {bytes start}
    (c : CodeAuthority bytes start a) : CodeAuthority bytes start (writesIn a spill output) :=
  ⟨c.code, fun p ex w => c.separate p ex w.1⟩

theorem widen {base : Val} {a : Authority} {spill output : Region} {s t : Cpu} {events}
    (run : LinkedReplay (family base) (writesIn a spill output) s events t) :
    LinkedReplay (family base) a s events t := by
  induction run with
  | nil => exact .nil _
  | @step before out image instr tail data live fetched form seen grants later ih =>
    refine .step (family := family base) (r := image) live fetched form seen ⟨grants.1, ?_⟩ ih
    intro action found p bytes
    obtain ⟨canon, permit⟩ := grants.2 action found p bytes
    refine ⟨canon, ?_⟩
    cases writing : action.write <;> simp only [writing, Bool.false_eq_true, if_false, if_true] at permit ⊢
    · exact permit
    · exact permit.1

theorem limit_add {base : Val} {a : Authority} {s : Cpu}
    (c : PointAdd.X86_64.Invocation base a s) :
    PointAdd.X86_64.Invocation base (writesIn a (PointAdd.X86_64.reserved s) (PointAdd.X86_64.outputBuffer s)) s :=
  ⟨c.pc, c.live, c.stackAligned, ⟨c.second.valid, c.second.grant⟩, c.separate, c.separateSecond, c.inputAligned, c.secondAligned, c.outputAligned, ⟨c.input.valid, c.input.grant⟩,
    output_write c.output, ⟨c.stackRead.valid, c.stackRead.grant⟩, spill_write c.stackWrite,
    ⟨c.returnRead.valid, c.returnRead.grant⟩, c.frameValid, ⟨c.tableRead.valid, c.tableRead.grant⟩,
    (fun p hit w => c.tableReadonly p hit w.1), c.frameInput, c.frameSecond, c.frameOutput,
    c.frameTable, c.outputTable, c.primeWord, c.inverseWord, c.coefficientWord, c.returnCanonical,
    c.parentImage, code_kept c.parentExec, c.childImage, fun k => code_kept (c.childExec k), c.targets⟩

theorem limit_double {base : Val} {a : Authority} {s : Cpu}
    (c : PointDouble.X86_64.Invocation base a s) :
    PointDouble.X86_64.Invocation base (writesIn a (PointDouble.X86_64.reserved s) (PointDouble.X86_64.outputBuffer s)) s :=
  ⟨c.pc, c.live, c.stackAligned, c.separate, c.inputAligned, c.outputAligned, ⟨c.input.valid, c.input.grant⟩,
    output_write c.output, ⟨c.stackRead.valid, c.stackRead.grant⟩, spill_write c.stackWrite,
    ⟨c.returnRead.valid, c.returnRead.grant⟩, c.frameValid, ⟨c.tableRead.valid, c.tableRead.grant⟩,
    (fun p hit w => c.tableReadonly p hit w.1), c.frameInput, c.frameOutput,
    c.frameTable, c.outputTable, c.primeWord, c.inverseWord, c.coefficientWord, c.returnCanonical,
    c.parentImage, code_kept c.parentExec, c.childImage, fun k => code_kept (c.childExec k), c.targets⟩

end Crypto.Secp256k1.PointMul.X86_64
