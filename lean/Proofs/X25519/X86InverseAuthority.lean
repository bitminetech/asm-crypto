import Proofs.X25519Invert.X86Native

namespace Crypto.X25519.Ladder.X86_64

open X86 Crypto.Baseline
namespace InverseAuthority

open Crypto.X25519.Invert.X86_64
open Crypto.Poly1305.X86_64 (CodeAuthority)

def restrict (outer : Authority) (s : Cpu) : Authority :=
  { outer with writable := fun p =>
      outer.writable p ∧ ((fullStack s).Contains p ∨ (resultRegion s).Contains p) }

theorem entry {outer : Authority} {s : Cpu} (r : EntryRegions outer s) :
    EntryRegions (restrict outer s) s :=
  { r with
    stackWrite := fun p h => ⟨(r.stackWrite p h).1, (r.stackWrite p h).2, Or.inl h⟩
    outputWrite := fun p h => ⟨(r.outputWrite p h).1, (r.outputWrite p h).2, Or.inr h⟩ }

theorem code {outer : Authority} {s : Cpu} {address : Val} {bytes : List (Array UInt8)}
    (r : CodeAuthority bytes address outer) : CodeAuthority bytes address (restrict outer s) :=
  ⟨r.code, fun p x w => r.separate p x w.1⟩

theorem codeRights {outer : Authority} {s : Cpu} {base : Val} (r : CodeRights base outer) :
    CodeRights base (restrict outer s) :=
  ⟨code r.caller, code r.multiply⟩

theorem tableRights {outer : Authority} {s : Cpu} {base : Val} (r : TableRights base outer) :
    TableRights base (restrict outer s) :=
  ⟨r.canonicalAddress, r.readable, fun i hi w => r.readOnly i hi w.1⟩

theorem linkReadOnly {outer : Authority} {s : Cpu} (r : EntryRegions outer s)
    (stackApart : (fullStack s).Disjoint (returnSlot s)) :
    ∀ p, (returnSlot s).Contains p → ¬(restrict outer s).writable p := by
  intro p h w
  rcases w.2 with ws | wr
  · exact stackApart p ⟨ws, h⟩
  · exact r.resultSeparateLink p ⟨wr, h⟩

theorem widen {outer : Authority} {caller s t : Cpu} {base : Val}
    {events : List Crypto.X86_64.Event}
    (run : LinkedReplay base (restrict outer caller) s events t) :
    LinkedReplay base outer s events t := by
  induction run with
  | nil => exact .nil _
  | step live fetched form observed grants _ ih =>
    refine .step live fetched form observed ⟨grants.1, ?_⟩ ih
    intro a present p touched
    have grant := grants.2 a present p touched
    refine ⟨grant.1, ?_⟩
    cases write : a.write <;> simp only [write, Bool.false_eq_true, if_false, if_true] at grant ⊢
    · exact grant.2
    · exact grant.2.1

theorem execute {outer : Authority} {base : Val} (s : Cpu)
    (pc : s.rip = base) (wake : s.ms = none) (images : CodeState base s)
    (cr : CodeRights base outer) (tr : TableRights base outer) (r : EntryRegions outer s)
    (link : canonical (s.mem.readSize .q (s.regs.get .rsp)) = true)
    (stackApart : (fullStack s).Disjoint (returnSlot s)) :
    LinkedReplay base (restrict outer s) s (boundaryEvents s) (boundary s) ∧
      NativeResult s (boundary s) ∧
      ∀ p, ¬(fullStack s).Contains p → ¬(resultRegion s).Contains p →
        (boundary s).mem.read p = s.mem.read p := by
  obtain ⟨path, result⟩ := native_inverts s pc wake images (codeRights cr) (tableRights tr)
    (entry r) link (linkReadOnly r stackApart)
  exact ⟨path, result, fun p hs hr => path.keeps_unwritable p (fun w => w.2.elim hs hr)⟩

end InverseAuthority
end Crypto.X25519.Ladder.X86_64
