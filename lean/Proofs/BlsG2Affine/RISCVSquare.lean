import Proofs.BlsG2Affine.RISCVChildBounds
import Proofs.BlsFp2Square.RISCVComplete
import Proofs.BlsFp2Square.RISCVTrace

namespace Crypto.BlsG2Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (CPU Addr)
open Crypto.Keccak256 (byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256 (frame_base_end)
open Crypto.BlsFpPow.RISCV64.Standard (ReadSame)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp6Mul.RISCV64 (view restrictMem restrict_reads restrict_writes restricted_exec
  restricted_scope default_view_read_words view_read_coefficients)
open Crypto.BlsFp2Inverse.RISCV64 (range_read range_write)

namespace Square
export Crypto.BlsFp2Square.RISCV64 (Invocation Image input destination stack constants parameters
  inputCoefficients extent)
end Square

theorem square_code {origin child : CPU} {resultSlot : Operand} {src : Operand} {off : Nat}
    (entry : Entered origin child ⟨resultSlot, .square src⟩ off) (image : Square.Image) :
    image.addr child = (Image.square image).address origin := by
  have pc := entry.pc
  change child.pc = (anchor origin riscvSquareDelta).pc at pc
  cases image <;> simp only [Crypto.BlsFp2Square.RISCV64.Image.addr, Image.address, pc]

private theorem square_pool {origin child : CPU} {resultSlot : Operand} {src : Operand} {off : Nat}
    (entry : Entered origin child ⟨resultSlot, .square src⟩ off) :
    Square.constants child = Crypto.BlsFp2Inverse.RISCV64.poolArea (inverseBase origin) := by
  have pc := entry.pc
  change child.pc = origin.pc + BitVec.ofInt 64 riscvSquareDelta at pc
  unfold Square.constants Crypto.BlsFp2Inverse.RISCV64.poolArea inverseBase anchor
    Crypto.BlsFpInverse.RISCV64.poolArea Crypto.BlsFp2Inverse.RISCV64.inverseAt
    Crypto.BlsFpInverse.RISCV64.powAt Crypto.BlsFpPow.RISCV64.poolArea Crypto.BlsFpPow.RISCV64.calleeBase
  rw [pc]
  have same (base : Addr) : base + BitVec.ofInt 64 riscvSquareDelta + 34328#64 =
      base + BitVec.ofInt 64 riscvInverseDelta + BitVec.ofInt 64 Crypto.BlsFp2Inverse.riscvInverseDelta +
        BitVec.ofInt 64 Crypto.BlsFpInverse.riscvPowDelta + BitVec.ofInt 64 Crypto.BlsFpPow.riscvMulDelta +
        BitVec.ofNat 64 Crypto.BlsFpMul.riscvModulusOffset := by
    simp only [BitVec.add_assoc]
    rfl
  exact congrArg (fun p => Region.mk p 56) (same origin.pc)

theorem square_stack {origin child : CPU} {resultSlot : Operand} {src : Operand} {off : Nat}
    (entry : Entered origin child ⟨resultSlot, .square src⟩ off) :
    Square.stack child = childFrame origin 384 := by
  change Region.mk (child.reg 2#5 - 384#64) 384 = Region.mk ((layout origin).workBase - 384#64) 384
  rw [entry.pointers.work]

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6500000 in
noncomputable def square_invocation {base : Addr} (c : Invocation base) {child : CPU} {off : Nat}
    (resultSlot : Operand) (src : Operand) (entry : Entered c.cpu child ⟨resultSlot, .square src⟩ off)
    (ctx : Context c child) (even : off % 2 = 0) (writable : resultSlot.buffer ≠ .input) (source : src.buffer ≠ .output)
    (ready : reduced (read (layout c.cpu) child.mem src)) :
    Square.Invocation (Image.address c.cpu (.square .wrapper)) := by
  let borrow := Square.parameters child
  let cpu := view borrow child
  let dst := resultSlot
  have gotSrc := entry.argument1 src rfl
  have gotDst := entry.argument0 dst rfl
  have si : Square.input child = src.area (layout c.cpu) := by
    change (⟨child.reg 11#5, 96⟩ : Region) = _
    rw [gotSrc]
    rfl
  have sd : Square.destination child = dst.area (layout c.cpu) := by
    change (⟨child.reg 10#5, 96⟩ : Region) = _
    rw [gotDst]
    rfl
  have st := square_stack entry
  have pool := square_pool entry
  have valid := valid_layout c
  have siValid := src.valid valid
  have sdValid := dst.valid valid
  have stValid := child_frame_valid c (n := 384) (by decide)
  have heldSrc (p : Addr) (yes : (Square.input child).Contains p) : borrow.protected p := by
    by_cases same : (Square.destination child).Contains p
    · exact .inr (.inl same)
    · exact .inl (.inr (.inr ⟨yes, same⟩))
  have stackHeld (p : Addr) (yes : (Square.stack child).Contains p) : (scope c.cpu).exclusive p :=
    .inr (child_inside c p (child_frame_inside c (by decide) p (st ▸ yes)))
  have dstHeld (p : Addr) (yes : (Square.destination child).Contains p) : (scope c.cpu).exclusive p :=
    output_exclusive c resultSlot writable p (sd ▸ yes)
  have codeHeld (img : Square.Image) (p : Addr) (hit : (Square.extent child img).Contains p) :
      (scope c.cpu).shared p := .inl ⟨.square img, by
    unfold Square.extent at hit
    rw [square_code entry img] at hit
    exact hit⟩
  have poolHeld (p : Addr) (hit : (Square.constants child).Contains p) : constants c.cpu p :=
    .inr (.inr (pool ▸ hit))
  have heldPool (p : Addr) (hit : (Square.constants child).Contains p) : borrow.protected p :=
    .inl (.inr (.inl hit))
  have readPool : Crypto.BlsFp2Square.RISCV64.ReadWindow (Square.constants child) child.mem := by
    refine range_read (pool.symm ▸ c.pool.extent) (pool.symm ▸ c.pool.aligned) ?_
    exact fun p hit => ctx.canRead p (c.readConstants p (poolHeld p hit))
  have preservedPool : ReadSame child.mem c.cpu.mem (Square.constants child) :=
    fun p hit => ctx.constant p (poolHeld p hit)
  have samePc : cpu.pc = (Image.square .wrapper).address c.cpu := entry.pc
  refine {
    cpu := cpu
    pc := samePc
    placed := ⟨?_, ?_, ?_⟩
    grants := ⟨?_, ?_, ?_, ?_, ?_⟩
    authority := restricted_scope borrow child.mem
    codeValid := ?_
    constantValid := pool.symm ▸ c.pool.extent
    inputValid := si.symm ▸ siValid
    resultValid := sd.symm ▸ sdValid
    stackValid := st.symm ▸ stValid
    stackSepCode := fun img p h => c.separated p (stackHeld p h.1) (codeHeld img p h.2)
    stackSepPool := fun p h => c.separated p (stackHeld p h.1) (.inr (.inl (poolHeld p h.2)))
    stackSepInput := fun p h => src.outsideChild valid (si ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    stackSepResult := fun p h => dst.outsideChild valid (sd ▸ h.2) (child_frame_inside c (by decide) p (st ▸ h.1))
    resultSepCode := fun img p h => c.separated p (dstHeld p h.1) (codeHeld img p h.2)
    resultSepPool := fun p h => c.separated p (dstHeld p h.1) (.inr (.inl (poolHeld p h.2)))
    inputAlias := ?_
    inputCanonical := ?_
    alignedStack := ?_
    alignedReturn := ?_
    alignedResult := sd.symm ▸ address_aligned c dst
    alignedInput := si.symm ▸ address_aligned c src
    modulusValue := ?_
    negInverseValue := ?_ }
  · intro img off fits
    rw [show img.addr cpu = (Image.square img).address c.cpu from square_code entry img]
    change UInt8.ofBitVec ((restrictMem borrow child.mem).read8 _) = _
    rw [Crypto.BlsFp6Mul.RISCV64.restricted_read8]
    exact ctx.mapped.code (.square img) off fits
  · intro img
    change (restrictMem borrow child.mem).canExec (img.addr child) _ = true
    have scopeCode (offset : Nat) (fits : offset < byteLength img.bytes + 2) :
        borrow.protected (img.addr child + BitVec.ofNat 64 offset) := by
      refine .inl (.inl ⟨img, caller_region_contains_offset _ ?_ offset fits⟩)
      unfold Square.extent
      rw [square_code entry img]
      exact (c.placement (.square img)).window.noWrap
    rw [restricted_exec scopeCode]
    rw [square_code entry img]
    exact ctx.mapped.exec (.square img)
  · intro img
    change (img.addr child).toNat % 2 = 0
    rw [square_code entry img]
    exact ctx.mapped.aligned (.square img)
  · change Crypto.BlsFp2Square.RISCV64.ReadWindow (Square.input child) (restrictMem borrow child.mem)
    apply restrict_reads (si.symm ▸ siValid) _ heldSrc
    rw [si]
    exact read_operand c ctx src source
  · exact restrict_reads (pool.symm ▸ c.pool.extent) readPool heldPool
  · refine restrict_writes (sd.symm ▸ sdValid) ?_ (fun _ hit => .inl hit)
    change Crypto.BlsFp2Square.RISCV64.WriteWindow (Square.destination child) child.mem
    rw [sd]
    exact write_operand c ctx resultSlot writable
  · refine restrict_reads (st.symm ▸ stValid) ?_ (fun _ hit => .inr (.inr hit))
    change Crypto.BlsFp2Square.RISCV64.ReadWindow (Square.stack child) child.mem
    rw [st]
    exact child_read c ctx (by decide) (by decide)
  · refine restrict_writes (st.symm ▸ stValid) ?_ (fun _ hit => .inr hit)
    change Crypto.BlsFp2Square.RISCV64.WriteWindow (Square.stack child) child.mem
    rw [st]
    exact child_write c ctx (by decide) (by decide)
  · intro img
    change (Square.extent child img).Valid
    unfold Square.extent
    rw [square_code entry img]
    exact (c.placement (.square img)).window.noWrap
  · change (Square.destination child).base = (Square.input child).base ∨ (Square.destination child).Disjoint (Square.input child)
    rw [sd, si]
    by_cases equal : dst = src
    · exact .inl (congrArg (fun x => (x.area (layout c.cpu)).base) equal)
    · exact .inr (Operand.disjoint valid equal)
  · change (Square.inputCoefficients (restrictMem borrow child.mem) (child.reg 11#5)).canonical
    rw [gotSrc]
    change (Crypto.BlsFp6Neg.readFp2 (restrictMem borrow child.mem) (src.address (layout c.cpu))).canonical
    rw [view_read_coefficients]
    exact ready
  · change (child.reg 2#5).toNat % 16 = 0
    rw [entry.pointers.work]
    have aligned := c.stackAligned
    have room := c.stackAvailable
    change 1648 ≤ _ at room
    have endpoint := frame_base_end (c.cpu.reg 2) 400 (by omega)
    change (c.cpu.reg 2 - 400#64).toNat % 16 = 0
    omega
  · change (child.reg 1#5).toNat % 2 = 0
    rw [entry.link, BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 2^64)]
    have codeEven := c.mapped.aligned .wrapper
    change c.cpu.pc.toNat % 2 = 0 at codeEven
    omega
  · change Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem borrow child.mem) (Square.constants child).base = _
    rw [show Crypto.BlsFpMul.RISCV64.readLimbs (restrictMem borrow child.mem) (Square.constants child).base =
      Crypto.BlsFpMul.RISCV64.readLimbs child.mem (Square.constants child).base from default_view_read_words _ _ _]
    have same := preservedPool.limbs (pool.symm ▸ c.pool.extent) (by change 48 ≤ 56; decide)
    rw [same, pool]
    exact c.poolMatch
  · change (restrictMem borrow child.mem).read64 ((Square.constants child).base + 48#64) = _
    rw [Crypto.BlsFp6Mul.RISCV64.restricted_read64]
    have same := preservedPool.word (pool.symm ▸ c.pool.extent) 48 (by change 48 + 8 ≤ 56; decide)
    rw [same, pool]
    exact c.inverseMatch

end Crypto.BlsG2Affine.RISCV64
