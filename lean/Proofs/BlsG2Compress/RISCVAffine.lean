import Proofs.BlsG2Compress.RISCVAffineMemory

namespace Crypto.BlsG2Compress.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.HMACSHA256 (regionSlice regionSlice_inside regionSlice_valid regionSlices_disjoint frame_base_end)
open Crypto.BlsFpPow.RISCV64.Standard (Window)
open Crypto.BlsFpNeg (ofLE_words)

local notation "AffineInv" => Crypto.BlsG2Affine.RISCV64.Invocation
local notation "affImage" => Crypto.BlsG2Affine.RISCV64.Image
local notation "affInput" => Crypto.BlsG2Affine.RISCV64.inputArea
local notation "affOutput" => Crypto.BlsG2Affine.RISCV64.outputArea
local notation "affFrame" => Crypto.BlsG2Affine.RISCV64.frame
local notation "affScope" => Crypto.BlsG2Affine.RISCV64.scope
local notation "affConstants" => Crypto.BlsG2Affine.RISCV64.constants
local notation "affLayout" => Crypto.BlsG2Affine.RISCV64.layout

theorem affine_entered {base : Addr} (c : Invocation base) : Entered base .affine (headEnd c.cpu) (affineEntry c.cpu) :=
  enter_effect .affine base _ (head_cursor c).pc

theorem affine_regions {base : Addr} (c : Invocation base) :
    affInput (affineEntry c.cpu) = input c.cpu ∧ affOutput (affineEntry c.cpu) = affineArea c.cpu ∧
    affFrame (affineEntry c.cpu) = regionSlice (frame c.cpu) 0 1648 := by
  have en := affine_entered c
  have cur := head_cursor c
  refine ⟨?_, ?_, ?_⟩
  · change (⟨(affineEntry c.cpu).reg 10#5, 288⟩ : Region) = _
    rw [en.first]
    exact congrArg (fun x => (⟨x, 288⟩ : Region)) cur.input
  · change (⟨(affineEntry c.cpu).reg 11#5, 192⟩ : Region) = _
    rw [en.second, affine_area_eq]
    exact congrArg (fun x => (⟨x, 192⟩ : Region)) cur.stack
  · change (⟨(affineEntry c.cpu).reg 2#5 - 1648#64, 1648⟩ : Region) = _
    rw [en.stack, cur.stack, BitVec.sub_sub, frame, Crypto.HMACSHA256.stackRegion_slice _ _ _ _ (by decide)]
    rfl

attribute [local irreducible] affineEntry

private theorem affine_address_pc {s t : CPU} (pc : s.pc = t.pc) (i : affImage) :
    i.address s = i.address t := by
  cases i with
  | wrapper => exact pc
  | multiply r =>
    cases r <;> simp [Crypto.BlsG2Affine.RISCV64.Image.address, Crypto.BlsG2Affine.RISCV64.anchor,
      Crypto.BlsFp2MulStandard.RISCV64.Image.addr, Crypto.BlsFp2MulStandard.RISCV64.address, pc]
  | square r =>
    cases r <;> simp [Crypto.BlsG2Affine.RISCV64.Image.address, Crypto.BlsG2Affine.RISCV64.anchor,
      Crypto.BlsFp2SquareStandard.RISCV64.Image.addr, Crypto.BlsFp2SquareStandard.RISCV64.address, pc]
  | inverse r =>
    simp [Crypto.BlsG2Affine.RISCV64.Image.address, Crypto.BlsG2Affine.RISCV64.inverseBase,
      Crypto.BlsG2Affine.RISCV64.anchor, pc]

private theorem affine_code {base : Addr} (c : Invocation base) (i : affImage) :
    i.address (affineEntry c.cpu) = (Image.affine i).address base c.cpu :=
  affine_address_pc (t := affineAnchor base c.cpu) (affine_entered c).pc i

private theorem affine_constants_at_pc {s t : CPU} (pc : s.pc = t.pc) (p : Addr)
    (held : affConstants s p) : affConstants t p := by
  have aligned : s = {s with pc := t.pc} := congrArg (fun addr => {s with pc := addr}) pc
  have inv : Crypto.BlsG2Affine.RISCV64.inverseConstants {s with pc := t.pc} p =
      Crypto.BlsG2Affine.RISCV64.inverseConstants t p := rfl
  have mul (op) : Crypto.BlsG2Affine.RISCV64.multiplyPool {s with pc := t.pc} op =
      Crypto.BlsG2Affine.RISCV64.multiplyPool t op := by cases op <;> rfl
  have sq (op) : Crypto.BlsG2Affine.RISCV64.squarePool {s with pc := t.pc} op =
      Crypto.BlsG2Affine.RISCV64.squarePool t op := by cases op <;> rfl
  have here : affConstants {s with pc := t.pc} p :=
    (congrArg (fun cpu => affConstants cpu p) aligned).mp held
  rcases here with h | ⟨op, h⟩ | ⟨op, h⟩
  · exact .inl (inv.mp h)
  · exact .inr (.inl ⟨op, (congrArg (fun r : Region => r.Contains p) (mul op)).mp h⟩)
  · exact .inr (.inr ⟨op, (congrArg (fun r : Region => r.Contains p) (sq op)).mp h⟩)

private theorem affine_scope_constants {base : Addr} (c : Invocation base) (p : Addr)
    (held : affConstants (affineEntry c.cpu) p) : affConstants (affineAnchor base c.cpu) p :=
  affine_constants_at_pc (s := affineEntry c.cpu) (t := affineAnchor base c.cpu) (affine_entered c).pc p held

private theorem coordinates_reduced (a : Crypto.BlsFp6Neg.Element)
    (h : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.coordinatePoint a)) (i : Fin 3) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsFp6Mul.coefficients a i) := by
  rcases h with ⟨x,y,z⟩
  fin_cases i
  · exact x
  · exact y
  · exact z

set_option maxRecDepth 19680 in
set_option maxHeartbeats 2800000 in
private theorem input_reduced {base : Addr} (c : Invocation base) (i : Fin 3) : Crypto.BlsFp6Mul.reduced
    (Crypto.BlsG2Affine.RISCV64.read (affLayout (affineEntry c.cpu)) (affineEntry c.cpu).mem (.input i)) := by
  let entry := affineEntry c.cpu
  have geometry : entry.reg 10#5 = (input c.cpu).base :=
    (affine_entered c).first.trans (head_cursor c).input
  have valid : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.RISCV64.inputPoint entry) :=
    (affine_point c (affine_entry c) geometry).symm ▸ c.canonical
  have values :
      Crypto.BlsG2Affine.RISCV64.read (affLayout entry) entry.mem (.input i) =
        Crypto.BlsFp6Mul.coefficients (Crypto.BlsG2Affine.RISCV64.inputValue entry) i := by
    fin_cases i <;> simp [Crypto.BlsG2Affine.RISCV64.inputValue, Crypto.BlsFp6Neg.readFp6,
      Crypto.BlsG2Affine.RISCV64.read, Crypto.BlsFp6Neg.gatherFp6, Crypto.BlsFp6Neg.readFp2,
      Crypto.BlsFp6Mul.coefficients, Crypto.BlsFp6MulV.representative, Crypto.BlsFp6Neg.Coefficients.bytes,
      Crypto.BlsFp2Add.Coefficients.bytes, ofLE_words, Crypto.BlsG2Affine.Operand.address,
      Crypto.BlsG2Affine.Operand.offset, Crypto.BlsG2Affine.Operand.buffer, Crypto.BlsG2Affine.Layout.region,
      Crypto.BlsFp6Neg.coefficientRegion, Crypto.BlsFp6Neg.coefficientOffset] <;> exact ⟨rfl,rfl⟩
  change Crypto.BlsFp6Mul.reduced (Crypto.BlsG2Affine.RISCV64.read (affLayout entry) entry.mem (.input i))
  rw [values]
  exact coordinates_reduced _ valid i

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
  have sp : t.reg 2#5 = c.cpu.reg 2#5 - 320#64 := en.stack.trans cur.stack
  have natural : (t.reg 2#5).toNat + 320 = (c.cpu.reg 2#5).toNat := by
    rw [sp]
    exact frame_base_end _ 320 (by have := c.stackAvailable; omega)
  have const := constants_stable c ctx
  have inv : Crypto.BlsG2Affine.RISCV64.inverseBase t = inverseAddress base := by
    unfold Crypto.BlsG2Affine.RISCV64.inverseBase inverseAddress Crypto.BlsG2Affine.RISCV64.anchor
    rw [en.pc]
  have mulPool (op : Crypto.BlsFp2MulStandard.Operation) :
      Crypto.BlsG2Affine.RISCV64.multiplyPool t op = affineMultiplyPool base op := by
    have same : t = affineAnchor base t :=
      congrArg (fun pc => {t with pc := pc}) en.pc
    calc
      Crypto.BlsG2Affine.RISCV64.multiplyPool t op = Crypto.BlsG2Affine.RISCV64.multiplyPool (affineAnchor base t) op :=
        congrArg (fun cpu => Crypto.BlsG2Affine.RISCV64.multiplyPool cpu op) same
      _ = _ := by cases op <;> rfl
  have sqPool (op : Crypto.BlsFp2SquareStandard.Operation) :
      Crypto.BlsG2Affine.RISCV64.squarePool t op = affineSquarePool base op := by
    have same : t = affineAnchor base t :=
      congrArg (fun pc => {t with pc := pc}) en.pc
    calc
      Crypto.BlsG2Affine.RISCV64.squarePool t op = Crypto.BlsG2Affine.RISCV64.squarePool (affineAnchor base t) op :=
        congrArg (fun cpu => Crypto.BlsG2Affine.RISCV64.squarePool cpu op) same
      _ = _ := by cases op <;> rfl
  have mapped : Crypto.BlsG2Affine.RISCV64.Mapped t t := by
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
    exact regionSlice_inside _ 1648 192 (frame_valid c) (by change 1648 + 192 ≤ 1968; decide) p h
  have frameStack (p : Addr) (h : (affFrame t).Contains p) : (frame c.cpu).Contains p := by
    rw [childStack] at h
    exact regionSlice_inside _ 0 1648 (frame_valid c) (by change 0 + 1648 ≤ 1968; decide) p h
  have heldCode (i : affImage) (p : Addr) (inside : (i.region t).Contains p) : codeMember base c.cpu p := by
    refine ⟨.affine i, ?_⟩
    unfold Crypto.BlsG2Affine.RISCV64.Image.region at inside
    rw [affine_code c i] at inside
    exact inside
  have narrow (p : Addr) (held : (affScope t).exclusive p) : (scope base c.cpu).exclusive p :=
    .inr (held.elim (outStack p) (frameStack p))
  have lit (p : Addr) (h : affConstants t p) : constantsMember base c.cpu p := .inl (affine_scope_constants c p h)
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
    stackAvailable := by change 1648 ≤ (t.reg 2#5).toNat; have := c.stackAvailable; omega
    stackRAM := ?_
    input := src.symm ▸ c.inputWindow
    output := ?_
    exponent := inv.symm ▸ const.exponent
    pool := inv.symm ▸ const.modulus
    inverseAdd := inv.symm ▸ const.inverseAdd
    inverseNegate := inv.symm ▸ const.inverseNegate
    inverseAddMatch := inv.symm ▸ const.inverseAddMatch
    inverseNegateMatch := inv.symm ▸ const.inverseNegateMatch
    multiplyPoolWindow := fun op => (mulPool op).symm ▸ const.multiplyPoolWindow op
    multiplyModulus := fun op => (mulPool op).symm ▸ const.multiplyModulus op
    multiplyInverse := (mulPool .multiply).symm ▸ const.multiplyInverse
    squarePoolWindow := fun op => (sqPool op).symm ▸ const.squarePoolWindow op
    squareModulus := fun op => (sqPool op).symm ▸ const.squareModulus op
    squareInverse := (sqPool .multiply).symm ▸ const.squareInverse
    one := inv.symm ▸ const.one
    inputOutput := fun p holds => c.stackInput p ⟨outStack p holds.2, src ▸ holds.1⟩
    inputStack := fun p holds => c.stackInput p ⟨frameStack p holds.2, src ▸ holds.1⟩
    outputStack := ?_
    separated := ?_
    readInput := fun p h => ctx.canRead p (c.readInput p (src ▸ h))
    writeOutput := fun p h => ctx.canWrite p (c.writeFrame p (outStack p h))
    readStack := fun p h => ctx.canRead p (c.readFrame p (frameStack p h))
    writeStack := fun p h => ctx.canWrite p (c.writeFrame p (frameStack p h))
    readConstants := fun p h => ctx.canRead p (c.readConstants p (lit p h))
    exponentMatch := inv.symm ▸ const.exponentValue
    oneMatch := inv.symm ▸ const.oneValue
    poolMatch := inv.symm ▸ const.modulusValue
    inverseMatch := inv.symm ▸ const.inverseValue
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
    have h := c.stackRAM.offset (k := 0) (size := 1648) (by decide) (by decide)
    exact h
  · rw [dst]
    refine ⟨regionSlice_valid _ 1648 192 (frame_valid c) (by change 1648 + 192 ≤ 1968; decide), ?_, ?_⟩
    · rw [affine_area_eq]
      have wrap := frame_base_end (c.cpu.reg 2#5) 320 (by have := c.stackAvailable; omega)
      have := c.alignedStack
      change (c.cpu.reg 2#5 - 320#64).toNat % 8 = 0
      omega
    · exact c.stackRAM.offset (k := 1648) (size := 192) (by decide) (by decide)
  · rw [dst, childStack]
    intro p held
    exact regionSlices_disjoint _ 0 1648 1648 192 (frame_valid c) (by decide)
      (by change 1648 + 192 ≤ 1968; decide) p held.symm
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

end Crypto.BlsG2Compress.RISCV64
