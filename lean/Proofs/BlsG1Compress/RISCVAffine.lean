import Proofs.BlsG1Compress.RISCVAffineMemory

namespace Crypto.BlsG1Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFpPow.RISCV64 (Window)
open Crypto.BlsFpNeg (ofLE_words)

local notation "AffineInv" => Crypto.BlsG1Affine.RISCV64.Invocation
local notation "affImage" => Crypto.BlsG1Affine.RISCV64.Image
local notation "affInput" => Crypto.BlsG1Affine.RISCV64.inputArea
local notation "affOutput" => Crypto.BlsG1Affine.RISCV64.outputArea
local notation "affFrame" => Crypto.BlsG1Affine.RISCV64.frame
local notation "affScope" => Crypto.BlsG1Affine.RISCV64.scope
local notation "affConstants" => Crypto.BlsG1Affine.RISCV64.constants
local notation "affLayout" => Crypto.BlsG1Affine.RISCV64.layout

theorem affine_entered {base : Addr} (c : Invocation base) : Entered base .affine (headEnd c.cpu) (affineEntry c.cpu) :=
  enter_effect .affine base _ (head_cursor c).pc

theorem affine_regions {base : Addr} (c : Invocation base) :
    affInput (affineEntry c.cpu) = input c.cpu ∧ affOutput (affineEntry c.cpu) = affineArea c.cpu ∧
    affFrame (affineEntry c.cpu) = regionSlice (frame c.cpu) 0 1376 := by
  have en := affine_entered c
  have cur := head_cursor c
  refine ⟨?_, ?_, ?_⟩
  · change (⟨(affineEntry c.cpu).reg 10#5, 144⟩ : Region) = _
    rw [en.first]
    exact congrArg (fun x => (⟨x, 144⟩ : Region)) cur.input
  · change (⟨(affineEntry c.cpu).reg 11#5, 96⟩ : Region) = _
    rw [en.second, affine_area_eq]
    exact congrArg (fun x => (⟨x, 96⟩ : Region)) cur.stack
  · change (⟨(affineEntry c.cpu).reg 2#5 - 1376#64, 1376⟩ : Region) = _
    rw [en.stack, cur.stack, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl

private theorem affine_code {base : Addr} (c : Invocation base) (i : affImage) :
    i.address (affineEntry c.cpu) = (Image.affine i).address base c.cpu := by
  have pc := (affine_entered c).pc
  cases i <;> simp only [Crypto.BlsG1Affine.RISCV64.Image.address, Image.address, affineAnchor,
    Crypto.BlsG1Affine.RISCV64.multiplyBase, Crypto.BlsG1Affine.RISCV64.inverseBase, pc]

private theorem affine_scope_constants {base : Addr} (c : Invocation base) (p : Addr) :
    affConstants (affineEntry c.cpu) p = affConstants (affineAnchor base c.cpu) p := by
  unfold Crypto.BlsG1Affine.RISCV64.constants Crypto.BlsG1Affine.RISCV64.inverseBase
  rw [(affine_entered c).pc]
  rfl

set_option maxRecDepth 16000 in
set_option maxHeartbeats 1300000 in
private theorem input_reduced {base : Addr} (c : Invocation base) (i : Fin 3) : Crypto.BlsG1Affine.reduced
    (Crypto.BlsG1Affine.RISCV64.read (affLayout (affineEntry c.cpu)) (affineEntry c.cpu).mem (.input i)) := by
  let entry := affineEntry c.cpu
  have geometry : entry.reg 10#5 = (input c.cpu).base :=
    (affine_entered c).first.trans (head_cursor c).input
  have pointAgrees := affine_point c (affine_entry c) geometry
  have valid := c.canonical
  rw [← pointAgrees] at valid
  change Crypto.BlsG1Affine.reduced (Crypto.BlsG1Affine.RISCV64.read (affLayout entry) entry.mem (.input i))
  fin_cases i
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.RISCV64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using valid.1
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.RISCV64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using valid.2.1
  · simpa only [Crypto.BlsG1Neg.Valid, Crypto.BlsG1Affine.RISCV64.inputPoint, Crypto.BlsFpNeg.Valid, ofLE_words]
      using valid.2.2

private theorem affineWindow {r : Region} (hw : Window r) :
    Crypto.BlsFpPow.RISCV64.Standard.Window r :=
  ⟨hw.extent, hw.aligned, hw.ram⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6500000 in
private def affineResources {base : Addr} (c : Invocation base) :
    { child : AffineInv (Callee.affine.base base) // child.cpu = affineEntry c.cpu ∧ child.ambient = scope base c.cpu } := by
  let t := affineEntry c.cpu
  have ctx := affine_entry c
  have en := affine_entered c
  have cur := head_cursor c
  have src := (affine_regions c).1
  have dst := (affine_regions c).2.1
  have childStack := (affine_regions c).2.2
  have sp : t.reg 2#5 = c.cpu.reg 2#5 - 224#64 := en.stack.trans cur.stack
  have natural : (t.reg 2#5).toNat + 224 = (c.cpu.reg 2#5).toNat := by
    rw [sp]
    exact frame_base_end _ 224 (by have := c.stackAvailable; omega)
  have const := constants_stable c ctx
  have inv : Crypto.BlsG1Affine.RISCV64.inverseBase t = inverseAddress base := by
    unfold Crypto.BlsG1Affine.RISCV64.inverseBase inverseAddress Crypto.BlsG1Affine.RISCV64.inverseAt
    rw [en.pc]
  have mapped : Crypto.BlsG1Affine.RISCV64.Mapped t t := by
    constructor
    · intro i
      rw [affine_code c i]
      exact ctx.loaded (.affine i)
    · intro i
      rw [affine_code c i]
      exact ctx.executable (.affine i)
    · intro i
      rw [affine_code c i]
      exact c.codeAligned (.affine i)
  have outStack (p : Addr) (h : (affOutput t).Contains p) : (frame c.cpu).Contains p := by
    rw [dst] at h
    exact regionSlice_inside _ 1376 96 (frame_valid c) (by change 1376 + 96 ≤ 1600; decide) p h
  have frameStack (p : Addr) (h : (affFrame t).Contains p) : (frame c.cpu).Contains p := by
    rw [childStack] at h
    exact regionSlice_inside _ 0 1376 (frame_valid c) (by change 0 + 1376 ≤ 1600; decide) p h
  have heldCode (i : affImage) (p : Addr) (inside : (i.region t).Contains p) : codeMember base c.cpu p := by
    refine ⟨.affine i, ?_⟩
    unfold Crypto.BlsG1Affine.RISCV64.Image.region at inside
    rw [affine_code c i] at inside
    exact inside
  have narrow (p : Addr) (held : (affScope t).exclusive p) : (scope base c.cpu).exclusive p :=
    .inr (held.elim (outStack p) (frameStack p))
  have lit (p : Addr) (h : affConstants t p) : constantsMember base c.cpu p := .inl ((affine_scope_constants c p) ▸ h)
  refine ⟨{
    cpu := t
    pc := en.pc
    mapped := mapped
    placement := fun i => by rw [affine_code c i]; exact ctx.place (.affine i)
    returnAligned := ?_
    stackAligned := by
      change (t.reg 2#5).toNat % 16 = 0
      have aligned := c.alignedStack
      omega
    stackAvailable := by change 1376 ≤ (t.reg 2#5).toNat; have := c.stackAvailable; omega
    stackRAM := ?_
    input := src.symm ▸ affineWindow c.inputWindow
    output := ?_
    exponent := inv.symm ▸ affineWindow const.exponent
    pool := inv.symm ▸ affineWindow const.modulus
    one := inv.symm ▸ affineWindow const.one
    inputOutput := fun p holds => c.stackInput p ⟨outStack p holds.2, src ▸ holds.1⟩
    inputStack := fun p holds => c.stackInput p ⟨frameStack p holds.2, src ▸ holds.1⟩
    outputStack := ?_
    separated := ?_
    readInput := fun p h => ctx.canRead p (c.readInput p (src ▸ h))
    writeOutput := fun p h => ctx.canWrite p (c.writeFrame p (outStack p h))
    readStack := fun p h => ctx.canRead p (c.readFrame p (frameStack p h))
    writeStack := fun p h => ctx.canWrite p (c.writeFrame p (frameStack p h))
    readConstants := fun p h => ctx.canRead p (c.readConstants p (lit p h))
    exponentMatch := by rw [inv]; exact const.exponentValue
    oneMatch := by rw [inv]; exact const.oneValue
    poolMatch := by rw [inv]; exact const.modulusValue
    inverseMatch := by rw [inv]; exact const.inverseValue
    inputReduced := input_reduced c
    ambient := scope base c.cpu
    ambientIncludes := ?_
    ambientConstantReadOnly := fun p h w => c.noConstantWrite p w (lit p h)
    permissions := ctx.authority }, rfl, rfl⟩
  · change (t.reg 1#5).toNat % 2 = 0
    rw [en.link, Callee.resume]
    have baseEven : base.toNat % 2 = 0 := c.codeAligned .wrapper
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64), Nat.add_mod, baseEven]
    decide
  · rw [show (affFrame t).base = _ from congrArg Region.base childStack]
    have h := c.stackRAM.offset (k := 0) (size := 1376) (by decide) (by decide)
    exact h
  · rw [dst]
    refine ⟨regionSlice_valid _ 1376 96 (frame_valid c) (by change 1376 + 96 ≤ 1600; decide), ?_, ?_⟩
    · rw [affine_area_eq]
      have wrap := frame_base_end (c.cpu.reg 2#5) 224 (by have := c.stackAvailable; omega)
      have := c.alignedStack
      change (c.cpu.reg 2#5 - 224#64).toNat % 8 = 0
      omega
    · exact c.stackRAM.offset (k := 1376) (size := 96) (by decide) (by decide)
  · rw [dst, childStack]
    intro p held
    exact regionSlices_disjoint _ 0 1376 1376 96 (frame_valid c) (by decide)
      (by change 1376 + 96 ≤ 1600; decide) p held.symm
  · intro p write read
    change (∃ i : affImage, (i.region t).Contains p) ∨ affConstants t p ∨ (affInput t).Contains p at read
    rcases read with ⟨i, held⟩ | literal | inp
    · exact c.noCodeWrite p (narrow p write) (heldCode i p held)
    · exact c.noConstantWrite p (narrow p write) (lit p literal)
    · exact c.stackInput p ⟨write.elim (outStack p) (frameStack p), src ▸ inp⟩
  · intro p held
    change ((∃ i : affImage, (i.region t).Contains p) ∨ affConstants t p ∨ (affInput t).Contains p) ∨
      (affScope t).exclusive p at held
    rcases held with (⟨i, code⟩ | literal | inp) | write
    · exact .inl (.inl (heldCode i p code))
    · exact .inl (.inr (.inl (lit p literal)))
    · exact .inl (.inr (.inr (src ▸ inp)))
    · exact .inr (narrow p write)

def affineInvocation {base : Addr} (c : Invocation base) : AffineInv (Callee.affine.base base) :=
  (affineResources c).val

theorem affineInvocation_cpu {base : Addr} (c : Invocation base) : (affineInvocation c).cpu = affineEntry c.cpu :=
  (affineResources c).property.1

theorem affineInvocation_scope {base : Addr} (c : Invocation base) : (affineInvocation c).ambient = scope base c.cpu :=
  (affineResources c).property.2

end Crypto.BlsG1Compress.RISCV64
