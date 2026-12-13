import Proofs.Ed25519Verify.ARM64AcceptedMemory
import Proofs.Ed25519Verify.ARM64ReducePair

namespace Crypto.Ed25519.Verify.ARM64

open Arm64 Crypto.Baseline Crypto.ARM64.Imported
open Crypto.Ed25519.FePow.ARM64 (fieldAt field_eq_of_cells)

theorem RootCursor.textCells {base scope root s off text}
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text)
    (p : BitVec 64) (h : text.Contains p) : s.mem.cells p = root.mem.cells p :=
  c.externalCells p (q.textOwned p h) (fun stack => q.textApart p ⟨stack, h⟩)

theorem RootCursor.textRead {base scope root s off text}
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text)
    {r : Region} (inside : ∀ p, r.Contains p → text.Contains p)
    (read : ∀ p, r.Contains p → root.mem.canRead p 1 = true) :
    ∀ p, r.Contains p → s.mem.canRead p 1 = true := by
  intro p h
  rw [canRead_cells_eq s.mem root.mem p 1]
  · exact read p h
  · intro i hi
    have zero : i = 0 := by omega
    simpa only [zero, show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero]
      using c.textCells q p (inside p h)

theorem RootCursor.textCode {base scope root s off text}
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text)
    {prog : Program} {r : Region} (atAddress : prog.base = r.base) (size : prog.code.length ≤ r.bytes)
    (loaded : prog.CodeLoaded root.mem) (fit : r.Valid)
    (inside : ∀ p, r.Contains p → text.Contains p) :
    prog.CodeLoaded s.mem := by
  apply codeLoaded_of_cells loaded
  intro i index
  rw [atAddress]
  exact c.textCells q _ (inside _ (caller_region_contains_offset r fit i (by omega)))

theorem RootCursor.textField {base scope root s off text}
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text)
    {r : Region} (width : r.bytes = 32) (fit : r.Valid) (inside : ∀ p, r.Contains p → text.Contains p) :
    fieldAt s r.base = fieldAt root r.base := by
  apply field_eq_of_cells
  intro i
  exact c.textCells q _ (inside _ (caller_region_contains_offset r fit i.val (width.symm ▸ i.isLt)))

private theorem transportCode {program : Program} {area : Region} {before after : Arm64.Memory}
    (geom : program.base = area.base ∧ program.code.length = area.bytes) (fits : area.Valid)
    (code : program.CodeLoaded before) (same : ∀ p, area.Contains p → after.cells p = before.cells p) :
    program.CodeLoaded after := by
  apply codeLoaded_of_cells code
  intro i hi
  rw [geom.1]
  exact same _ (caller_region_contains_offset area fits i (geom.2 ▸ hi))

set_option maxRecDepth 14000 in
theorem AddImages.current {base scope root s off text} (h : AddImages base text root.mem)
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text) :
    AddImages base text s.mem := by
  open Crypto.Ed25519.PointAdd.ARM64 in
  refine ⟨transportCode (wrapperCode _) h.wrapperFits h.wrapper
    (fun p hit => c.textCells q p (h.wrapperInside p hit)), ?_, h.wrapperFits, h.childFits,
    h.coefficientFits, h.wrapperInside, h.childInside, h.coeffInside, ?_,
    c.textRead q h.coeffInside h.coeffRead⟩
  · intro op
    exact transportCode (Crypto.Ed25519.PointAdd.ARM64.childrenCode _ op) (h.childFits op) (h.child op)
      (fun p hit => c.textCells q p (h.childInside op p hit))
  · intro i
    have hit := caller_region_contains_offset _ h.coefficientFits i.val i.isLt
    have same := c.textCells q _ (h.coeffInside _ hit)
    rw [show s.mem.read8 _ = root.mem.read8 _ from by unfold Memory.read8; rw [same]]
    exact h.coefficient i

set_option maxRecDepth 14000 in
theorem EncodeImages.current {base scope root s off text} (h : EncodeImages base text root.mem)
    (c : RootCursor base scope root s off) (q : PreludeInput base scope root text) :
    EncodeImages base text s.mem := by
  refine ⟨?_, ?_, ?_, ?_, h.encoderFits, h.powerFits, h.multiplierFits, h.freezeFits,
    h.exponentFits, h.encoderInside, h.powerInside, h.multiplyInside, h.freezeInside, h.exponentInside, ?_,
    c.textRead q h.exponentInside h.literalRead⟩
  · exact transportCode ⟨rfl, rfl⟩ h.encoderFits h.encoder (fun p h' => c.textCells q p (h.encoderInside p h'))
  · exact transportCode ⟨rfl, rfl⟩ h.powerFits h.power (fun p h' => c.textCells q p (h.powerInside p h'))
  · exact transportCode ⟨rfl, rfl⟩ h.multiplierFits h.multiply (fun p h' => c.textCells q p (h.multiplyInside p h'))
  · exact transportCode ⟨rfl, rfl⟩ h.freezeFits h.freeze (fun p h' => c.textCells q p (h.freezeInside p h'))
  · exact (c.textField q rfl h.exponentFits h.exponentInside).trans h.literal

end Crypto.Ed25519.Verify.ARM64
