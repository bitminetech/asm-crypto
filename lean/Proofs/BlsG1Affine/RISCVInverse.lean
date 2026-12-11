import Proofs.BlsG1Affine.RISCVDispatch
import Proofs.BlsFp2Inverse.RISCVInverseCall

namespace Crypto.BlsG1Affine.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU)
open Crypto.RISCV64.SailPort (RAMWindow)
open Crypto.BlsFpPow.RISCV64 (ReadSame)
open Crypto.HMACSHA256 (frame_base_end stackRegion)
open Crypto.BlsFp2Inverse.RISCV64 (even_offset)

abbrev FpInvocation := Crypto.BlsFpInverse.RISCV64.Standard.Invocation

def inverseSite : Site := ⟨.temporary 0, .inverse (.input 2)⟩

theorem inverse_source {origin s : CPU} {off}
    (entry : Entered origin s inverseSite off) :
    Crypto.BlsFpInverse.RISCV64.Standard.inputArea s = (Operand.input 2).area (layout origin) := by
  unfold Crypto.BlsFpInverse.RISCV64.Standard.inputArea Operand.area
  rw [entry.argument0 (.input 2) rfl]

theorem inverse_output {origin s : CPU} {off}
    (entry : Entered origin s inverseSite off) :
    Crypto.BlsFpInverse.RISCV64.Standard.outputArea s = (Operand.temporary 0).area (layout origin) := by
  unfold Crypto.BlsFpInverse.RISCV64.Standard.outputArea Operand.area
  rw [entry.argument1 (.temporary 0) rfl]

theorem inverse_frame {origin s : CPU} {off}
    (entry : Entered origin s inverseSite off) :
    Crypto.BlsFpInverse.RISCV64.Standard.frame s = (layout origin).child := by
  rw [child_stack]
  unfold Crypto.BlsFpInverse.RISCV64.Standard.frame stackRegion
  rw [entry.pointers.work]

private theorem source_inside {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Addr)
    (hit : (Crypto.BlsFpInverse.RISCV64.Standard.inputArea s).Contains p) : (inputArea c.cpu).Contains p :=
  Operand.inside (valid_layout c) (op := .input 2) (inverse_source entry ▸ hit)

private theorem owns_output {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Addr)
    (hit : (Crypto.BlsFpInverse.RISCV64.Standard.outputArea s).Contains p) : (frame c.cpu).Contains p :=
  work_inside c p (Operand.inside (valid_layout c) (op := .temporary 0) (inverse_output entry ▸ hit))

private theorem inverse_code (s : CPU) :
    Crypto.BlsFpInverse.RISCV64.Standard.inverseArea (inverseBase s) = (Image.inverse).region s ∧
    Crypto.BlsFpInverse.RISCV64.Standard.powerArea (inverseBase s) = (Image.power).region s ∧
    Crypto.BlsFpInverse.RISCV64.Standard.productArea (inverseBase s) = (Image.multiply).region s := by
  refine ⟨rfl, rfl, ?_⟩
  have location := multiply_location s
  unfold Image.region Image.address Crypto.BlsFpInverse.RISCV64.Standard.productArea
    Crypto.BlsFpPow.RISCV64.Standard.childArea
  change Crypto.BlsFpMul.RISCV64.StandardCall.codeRegion (Crypto.BlsFpInverse.RISCV64.Standard.productAt (inverseBase s)) =
    ⟨multiplyBase s, _⟩
  rw [location]
  rfl

private theorem inverse_shared {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Addr)
    (held : (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseBase c.cpu) s).shared p) : (scope c.cpu).shared p := by
  rcases held with inv | pow | prod | pool | one | exponent | input
  · exact .inl ⟨.inverse, (inverse_code c.cpu).1 ▸ inv⟩
  · exact .inl ⟨.power, (inverse_code c.cpu).2.1 ▸ pow⟩
  · exact .inl ⟨.multiply, (inverse_code c.cpu).2.2 ▸ prod⟩
  · exact .inr (.inl (.inr (.inr pool)))
  · exact .inr (.inl (.inr (.inl one)))
  · exact .inr (.inl (.inl exponent))
  · exact .inr (.inr (source_inside c entry p input))

private theorem inverse_exclusive {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Addr)
    (held : (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseBase c.cpu) s).exclusive p) : (scope c.cpu).exclusive p :=
  .inr (held.elim (owns_output c entry p) (fun stack => child_inside c p (inverse_frame entry ▸ stack)))

theorem inverse_held {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (p : Addr)
    (held : (Crypto.BlsFpInverse.RISCV64.Standard.scope (inverseBase c.cpu) s).protected p) : c.ambient.protected p :=
  c.ambientIncludes p (held.elim (fun shared => .inl (inverse_shared c entry p shared))
    (fun write => .inr (inverse_exclusive c entry p write)))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 4500000 in
noncomputable def inverse_invocation {base : Addr} (c : Invocation base) {s : CPU} {off}
    (entry : Entered c.cpu s inverseSite off) (ctx : Context c s) (even : off % 2 = 0)
    (canonical : reduced (read (layout c.cpu) s.mem (.input 2))) :
    FpInvocation (inverseBase c.cpu) := by
  have oldSpace := c.stackAvailable
  change 1376 ≤ (c.cpu.reg 2).toNat at oldSpace
  have workEnd := frame_base_end (c.cpu.reg 2) 256 (by omega)
  have alignment := c.stackAligned
  have stackRead (p : Addr) (held : (Crypto.BlsFpInverse.RISCV64.Standard.frame s).Contains p) :=
    child_inside c p (inverse_frame entry ▸ held)
  have exp : ReadSame s.mem c.cpu.mem (Crypto.BlsFpInverse.RISCV64.Standard.exponentArea (inverseBase c.cpu)) :=
    fun p held => ctx.constant p (.inl held)
  have one : ReadSame s.mem c.cpu.mem (Crypto.BlsFpInverse.RISCV64.Standard.oneArea (inverseBase c.cpu)) :=
    fun p held => ctx.constant p (.inr (.inl held))
  have pool : ReadSame s.mem c.cpu.mem (Crypto.BlsFpInverse.RISCV64.Standard.poolArea (inverseBase c.cpu)) :=
    fun p held => ctx.constant p (.inr (.inr held))
  refine {
    cpu := s
    pc := entry.pc
    codeAligned := ctx.mapped.aligned .inverse
    inverseCode := ctx.mapped.code .inverse
    inversePlacement := ctx.placement .inverse
    powerCode := ctx.mapped.code .power
    powerPlacement := ctx.placement .power
    productCode := ?_
    productPlacement := ?_
    returnAligned := ?_
    stackAligned := ?_
    stackAvailable := ?_
    stackRAM := ?_
    input := (inverse_source entry).symm ▸ operand_window c (.input 2)
    output := (inverse_output entry).symm ▸ operand_window c (.temporary 0)
    literal := c.exponent
    pool := c.pool
    one := c.one
    disjoint := ?_
    stackInput := ?_
    stackOutput := ?_
    separated := fun p owned held => c.separated p (inverse_exclusive c entry p owned) (inverse_shared c entry p held)
    inputRead := fun p owns => ctx.canRead p (c.readInput p (source_inside c entry p owns))
    stackRead := fun p owns => ctx.canRead p (c.readStack p (stackRead p owns))
    stackWrite := fun p owns => ctx.canWrite p (c.writeStack p (stackRead p owns))
    outputWrite := fun p owns => ctx.canWrite p (c.writeStack p (owns_output c entry p owns))
    exponentRead := fun p owns => ctx.canRead p (c.readConstants p (.inl owns))
    oneRead := fun p owns => ctx.canRead p (c.readConstants p (.inr (.inl owns)))
    poolRead := fun p owns => ctx.canRead p (c.readConstants p (.inr (.inr owns)))
    exponentMatch := (congrArg _ (exp.limbs c.exponent.extent (by change 48 ≤ 48; decide))).trans c.exponentMatch
    oneMatch := (congrArg _ (one.limbs c.one.extent (by change 48 ≤ 48; decide))).trans c.oneMatch
    poolMatch := (pool.limbs c.pool.extent (by change 48 ≤ 56; decide)).trans c.poolMatch
    inverseMatch := (pool.word c.pool.extent 48 (by change 48 + 8 ≤ 56; decide)).trans c.inverseMatch
    inputReduced := ?_ }
  · rw [← multiply_location]
    exact ctx.mapped.code .multiply
  · rw [← multiply_location]
    exact ctx.placement .multiply
  · rw [entry.link]
    exact even_offset _ _ (ctx.mapped.aligned .wrapper) (by omega)
  · rw [entry.pointers.work]
    change (c.cpu.reg 2 - 256#64).toNat % 16 = 0
    omega
  · rw [entry.pointers.work]
    change 1120 ≤ (c.cpu.reg 2 - 256#64).toNat
    omega
  · rw [inverse_frame entry]
    exact c.stackRAM.prefix (by decide)
  · rw [inverse_source entry, inverse_output entry]
    exact Operand.disjoint (valid_layout c) (by decide)
  · rw [inverse_source entry, inverse_frame entry]
    exact fun p h => Operand.outsideChild (valid_layout c) h.2 h.1
  · rw [inverse_output entry, inverse_frame entry]
    exact fun p h => Operand.outsideChild (valid_layout c) h.2 h.1
  · unfold Crypto.BlsFpInverse.RISCV64.Standard.inputValue
    rw [inverse_source entry]
    exact canonical

end Crypto.BlsG1Affine.RISCV64
