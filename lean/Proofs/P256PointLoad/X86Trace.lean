import Proofs.P256PointLoad.X86Public

namespace Crypto.P256.PointLoad.X86_64

open X86
open Crypto.ARM64.Imported (DataAccess)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Poly1305.X86_64 (dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)

set_option maxRecDepth 19500
set_option maxHeartbeats 8500000

private theorem wrapper_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Image.parent.observes s i = Crypto.Poly1305.X86_64.localAccesses s i :=
  (local_observations (wrapper_form supported) s).trans (scalar_access supported)

private theorem operand_access {i : Instr} (supported : (wrapperShape i.op).isSome = true) (s : Cpu) :
    Crypto.Poly1305.X86_64.localAccesses s i = Crypto.X86_64.dataAccesses i s := by
  obtain ⟨op, size⟩ := i
  obtain ⟨⟨shape, form⟩, _⟩ := Option.isSome_iff_exists.mp supported
  change op = shape.op at form
  subst op
  cases shape <;> rfl

private theorem supported_operands {i : Instr} (supported : (wrapperShape i.op).isSome = true) :
    Crypto.X86_64.ScalarLeaf i := by
  obtain ⟨shape, _⟩ := Option.isSome_iff_exists.mp supported
  exact ⟨shape.val, shape.property⟩

private theorem data_defined {off : Nat} {ops : List Instr} (checked : checkPath off ops = true) (s : Cpu) :
    ∃ data, dataEvents ops s = some data := by
  induction ops generalizing off s with
  | nil => exact ⟨[], rfl⟩
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    obtain ⟨here, now⟩ := Crypto.X86_64.scalar_accesses_defined i s (supported_operands supported)
    obtain ⟨there, next⟩ := ih checked.2 (step i s)
    exact ⟨here ++ there, by rw [dataEvents, operand_access supported, now, next]; rfl⟩

theorem parent_public {off : Nat} {ops : List Instr} {s t : Cpu} (checked : checkPath off ops = true) (pc : s.rip = t.rip)
    (liveS : (execute ops s).ms = none) (liveT : (execute ops t).ms = none)
    (data : dataEvents ops s = dataEvents ops t) :
    parentTrace ops s = parentTrace ops t := by
  induction ops generalizing off s t with
  | nil => rfl
  | cons i rest ih =>
    simp only [checkPath, Bool.and_eq_true] at checked
    have supported := checked.1.1.2
    have form := supported_operands supported
    obtain ⟨left, seenS⟩ := Crypto.X86_64.scalar_accesses_defined i s form
    obtain ⟨right, seenT⟩ := Crypto.X86_64.scalar_accesses_defined i t form
    have shapeS := Crypto.X86_64.dataAccesses_forms i s form
    have shapeT := Crypto.X86_64.dataAccesses_forms i t form
    have length : left.length = right.length := by
      rw [seenS] at shapeS
      rw [seenT] at shapeT
      cases casesShape : Crypto.X86_64.accessForms i <;> simp_all
    obtain ⟨backS, tailS⟩ := data_defined checked.2 (step i s)
    obtain ⟨backT, tailT⟩ := data_defined checked.2 (step i t)
    have flattened : left ++ backS = right ++ backT := by
      simpa only [dataEvents, operand_access supported, seenS, seenT, tailS, tailT,
        Option.bind_some, Option.map_some, Option.some.injEq] using data
    obtain ⟨head, after⟩ := List.append_inj flattened length
    have here : (s.rip, i, (Image.parent.observes s i).getD []) =
        (t.rip, i, (Image.parent.observes t i).getD []) := by
      rw [wrapper_access supported, wrapper_access supported, operand_access supported, operand_access supported, seenS, seenT, pc, head]
    cases rest with
    | nil => exact congrArg (· :: []) here
    | cons j rest =>
      have beforeS := execute_live_before _ s liveS
      have beforeT := execute_live_before _ t liveT
      have afterS := execute_live_before (j :: rest) (step i s) liveS
      have afterT := execute_live_before (j :: rest) (step i t) liveT
      have straight : Crypto.X86_64.linear i = true := by simpa using checked.1.2
      have next : (step i s).rip = (step i t).rip := by
        rw [Crypto.X86_64.linear_pc form beforeS afterS straight, Crypto.X86_64.linear_pc form beforeT afterT straight, pc]
      exact congrArg₂ List.cons here (ih checked.2 next liveS liveT (by rw [tailS, tailT, after]))

end Crypto.P256.PointLoad.X86_64
