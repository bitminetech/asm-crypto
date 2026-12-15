import Proofs.Secp256k1LiftX.X86CallBound
import Proofs.Secp256k1LiftX.X86RootCheck

namespace Crypto.Secp256k1.LiftX.X86_64

open X86
open Crypto.Baseline (Authority)
open Crypto.X86_64 (byteView byteView_read64)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.Baseline (Region)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside disjoint_subsets stackRegion stackRegion_slice)

set_option maxRecDepth 18000
set_option maxHeartbeats 8800000

open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.ARM64.Imported (DataAccess)
open Crypto.Poly1305.X86_64 (DataGrants dataEvents execute_live_before)
open Crypto.Kzg.FrFromBytes.X86_64 (wrapperShape wrapper_form)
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

theorem Invocation.canonical_site {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) (off : Nat)
    (h : off < Crypto.Keccak256.byteLength image) :
    canonical (base + BitVec.ofNat 64 off) = true :=
  ((c.access .parent).code off h).1


theorem Invocation.block {base : BitVec 64} {a : Authority} {s : Cpu} (c : Invocation base a s) {u : Cpu} {trace off} {ops : List Instr}
    (path : LinkedReplay (family base) a s trace u)
    (checked : checkPath off ops = true)
    (site : u.rip = base + BitVec.ofNat 64 off)
    (grants : DataGrants a ops u) (live : (execute ops u).ms = none) :
    LinkedReplay (family base) a u (parentTrace ops u) (execute ops u) := by
  have access := c.access .parent
  obtain ⟨events,replay⟩ := path_replay checked site (path.keeps_code access (c.code .parent))
    ⟨access.code,access.separate⟩ grants live
  rw [← parent_trace replay]
  exact parent_linked replay

end Crypto.Secp256k1.LiftX.X86_64
