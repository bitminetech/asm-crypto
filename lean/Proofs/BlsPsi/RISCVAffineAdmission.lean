import Proofs.BlsPsi.RISCVAffineValues

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.BlsPsi2 (stateArea xyArea)
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64 (Window ReadSame)
open Crypto.BlsFpMul.RISCV64 (readLimbs)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint frame_base_end)


theorem affine_frame_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (affineFrame c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 0+1648 ≤ 2048; decide) p

theorem affine_scratch_inside {base : Addr} (c : Invocation base) (p : Addr) :
    (affineScratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1648+192 ≤ 2048; decide) p

theorem affine_scratch_disjoint {base : Addr} (c : Invocation base) :
    (affineFrame c.cpu).Disjoint (affineScratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by change 0+1648 ≤ 1648; decide) (by change 1648+192 ≤ 2048; decide)

theorem scratch_window {base : Addr} (c : Invocation base) : Window (affineScratch c.cpu) := by
  refine ⟨regionSlice_valid _ _ _ (frame_valid c) (by change 1648+192 ≤ 2048; decide),?_,?_⟩
  · rw [affine_scratch_shape]
    have align := c.stackAligned
    have ends := frame_base_end (c.cpu.reg 2) 400 (by have h := c.stackAvailable; change 2048 ≤ _ at h; omega)
    change (c.cpu.reg 2-400#64).toNat % 8 = 0
    change (c.cpu.reg 2-400#64).toNat+400 = (c.cpu.reg 2).toNat at ends
    omega
  · exact c.stackRAM.offset (k := 1648) (size := 192) (by decide) (by decide)

private theorem standardWindow {r : Region} (w : Window r) : Crypto.BlsFpPow.RISCV64.Standard.Window r :=
  ⟨w.extent,w.aligned,w.ram⟩

private theorem pair_values (m : Arm64.Memory) (addr : Addr) :
    ((readLimbs m addr).value, (readLimbs m (addr+48#64)).value) =
      Crypto.BlsFp6MulV.representative (Crypto.BlsFp6Neg.readFp2 m addr).bytes := by
  simp only [Crypto.BlsFp6MulV.representative,Crypto.BlsFp6Neg.readFp2,
    Crypto.BlsFp2Add.Coefficients.bytes,Crypto.BlsFpNeg.ofLE_words]
  rfl

private theorem reduced_of_point (a : Crypto.BlsFp6Neg.Element)
    (valid : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.coordinatePoint a)) (i : Fin 3) :
    Crypto.BlsFp6Mul.reduced (Crypto.BlsFp6Mul.coefficients a i) := by
  rcases valid with ⟨hx,hy,hz⟩
  fin_cases i
  · exact hx
  · exact hy
  · exact hz

private theorem affine_reduced {base : Addr} {c : Invocation base} {s : CPU} (e : AffineEntry c s)
    (i : Fin 3) : Crypto.BlsFp6Mul.reduced
      (Crypto.BlsG2Affine.RISCV64.read (Crypto.BlsG2Affine.RISCV64.layout s) s.mem (.input i)) := by
  have original := c.canonical
  have agrees := affine_input_value e
  have valid : Crypto.BlsG2Neg.Valid (Crypto.BlsG2Affine.RISCV64.inputPoint s) := agrees.symm ▸ original
  have tuple :
      Crypto.BlsG2Affine.RISCV64.read (Crypto.BlsG2Affine.RISCV64.layout s) s.mem (.input i) =
        Crypto.BlsFp6Mul.coefficients (Crypto.BlsG2Affine.RISCV64.inputValue s) i := by
    fin_cases i <;>
      simp only [Crypto.BlsG2Affine.RISCV64.read,Crypto.BlsFp6Mul.coefficients,
        Crypto.BlsG2Affine.RISCV64.inputValue,Crypto.BlsFp6Neg.readFp6,Crypto.BlsFp6Neg.gatherFp6,
        Crypto.BlsFp6Neg.Coefficients.bytes] <;> exact pair_values _ _
  rw [tuple]
  exact reduced_of_point (Crypto.BlsG2Affine.RISCV64.inputValue s) valid i

set_option maxRecDepth 13000 in
set_option maxHeartbeats 8000000 in
def affine_invocation {base : Addr} {c : Invocation base} {s : CPU} (e : AffineEntry c s) :
    Crypto.BlsG2Affine.RISCV64.Invocation (Child.affine.base base) := by
  let geometry := affine_geometry e
  have constants := affine_constants_match e
  have anchors := affine_base_agrees e
  have inputOutput : (Crypto.BlsG2Affine.RISCV64.inputArea s).Disjoint (Crypto.BlsG2Affine.RISCV64.outputArea s) := by
    rw [geometry.input,geometry.output]
    exact fun p both => c.pointStack p ⟨both.1,affine_scratch_inside c p both.2⟩
  have inputStack : (Crypto.BlsG2Affine.RISCV64.inputArea s).Disjoint (Crypto.BlsG2Affine.RISCV64.frame s) := by
    rw [geometry.input,geometry.frame]
    exact fun p both => c.pointStack p ⟨both.1,affine_frame_inside c p both.2⟩
  have outputStack : (Crypto.BlsG2Affine.RISCV64.outputArea s).Disjoint (Crypto.BlsG2Affine.RISCV64.frame s) := by
    rw [geometry.output,geometry.frame]
    exact fun p both => affine_scratch_disjoint c p both.symm
  have excl (p : Addr) (held : (Crypto.BlsG2Affine.RISCV64.scope s).exclusive p) : (scope base c.cpu).exclusive p := by
    change (Crypto.BlsG2Affine.RISCV64.outputArea s).Contains p ∨ (Crypto.BlsG2Affine.RISCV64.frame s).Contains p at held
    rw [geometry.output,geometry.frame] at held
    exact .inr (held.elim (affine_scratch_inside c p) (affine_frame_inside c p))
  have consts (p : Addr) (contained : Crypto.BlsG2Affine.RISCV64.constants s p) : constantMember base c.cpu p := by
    have stable : Crypto.BlsG2Affine.RISCV64.constants s p =
        Crypto.BlsG2Affine.RISCV64.constants (withCode c.cpu (Child.affine.base base)) p := by
      unfold Crypto.BlsG2Affine.RISCV64.constants Crypto.BlsG2Affine.RISCV64.inverseConstants
      rw [anchors]
      simp only [affine_multiply_agrees e, affine_square_agrees e]
      rfl
    rw [stable] at contained
    exact .inr (.inr (.inr (.inr contained)))
  have codeMem (i : Crypto.BlsG2Affine.RISCV64.Image) (p : Addr) (held : (i.region s).Contains p) : codeMember base c.cpu p := by
    refine ⟨.affine i,?_⟩
    change (⟨(Image.affine i).address c.cpu base,Crypto.Keccak256.byteLength i.bytes+2⟩ : Region).Contains p
    rw [← affine_image_address e.pc]
    exact held
  refine {
    cpu := s, pc := e.pc, mapped := affine_mapping e, placement := ?_,
    returnAligned := geometry.continuation, stackAligned := geometry.stackAligned,
    stackAvailable := geometry.stackAvailable, stackRAM := ?_,
    input := geometry.input.symm ▸ standardWindow c.point, output := geometry.output.symm ▸ standardWindow (scratch_window c),
    exponent := by rw [anchors]; exact standardWindow c.exponent,
    pool := by rw [anchors]; exact standardWindow c.affinePool,
    one := by rw [anchors]; exact standardWindow c.affineOne,
    inverseAdd := by rw [anchors]; exact standardWindow c.inverseAdd,
    inverseNegate := by rw [anchors]; exact standardWindow c.inverseNegate,
    inverseAddMatch := constants.inverseAddMatch, inverseNegateMatch := constants.inverseNegateMatch,
    multiplyPoolWindow := fun op => by rw [affine_multiply_agrees e]; exact standardWindow (c.multiplyPoolWindow op),
    squarePoolWindow := fun op => by rw [affine_square_agrees e]; exact standardWindow (c.squarePoolWindow op),
    multiplyModulus := constants.multiplyModulus, multiplyInverse := constants.multiplyInverse,
    squareModulus := constants.squareModulus, squareInverse := constants.squareInverse,
    inputOutput := inputOutput, inputStack := inputStack, outputStack := outputStack,
    separated := ?_, readInput := ?_, writeOutput := ?_, readStack := ?_, writeStack := ?_,
    readConstants := fun p hp => e.ctx.canRead p (c.readConstants p (consts p hp)),
    exponentMatch := constants.exponent, oneMatch := constants.one, poolMatch := constants.pool,
    inverseMatch := constants.inverse, inputReduced := affine_reduced e,
    ambient := scope base c.cpu, ambientIncludes := ?_, ambientConstantReadOnly := ?_,
    permissions := e.ctx.authority
  }
  · intro i
    rw [affine_image_address (origin := c.cpu) e.pc]
    exact e.ctx.mapped.sail (.affine i)
  · rw [geometry.frame]
    exact c.stackRAM.offset (k := 0) (size := 1648) (by decide) (by decide)
  · intro p own shared
    rcases shared with ⟨i,hit⟩ | known | pt
    · exact c.separated p (excl p own) (.inl (codeMem i p hit))
    · exact c.separated p (excl p own) (.inr (.inl (consts p known)))
    · rcases own with out | st
      · exact inputOutput p ⟨pt,out⟩
      · exact inputStack p ⟨pt,st⟩
  · intro p held
    rw [geometry.input] at held
    exact e.ctx.canRead p (c.readPoint p held)
  · intro p held
    rw [geometry.output] at held
    exact e.ctx.canWrite p (c.writeStack p (affine_scratch_inside c p held))
  · intro p held
    rw [geometry.frame] at held
    exact e.ctx.canRead p (c.readStack p (affine_frame_inside c p held))
  · intro p held
    rw [geometry.frame] at held
    exact e.ctx.canWrite p (c.writeStack p (affine_frame_inside c p held))
  · intro p held
    rcases held with (⟨i,hit⟩ | constant | input) | output
    · exact .inl (.inl (codeMem i p hit))
    · exact .inl (.inr (.inl (consts p constant)))
    · rw [geometry.input] at input
      exact .inl (.inr (.inr input))
    · exact .inr (excl p output)
  · intro p constant exclusive
    exact c.separated p exclusive (.inr (.inl (consts p constant)))

end Crypto.BlsPsi.RISCV64
