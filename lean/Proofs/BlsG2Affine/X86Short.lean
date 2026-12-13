import Proofs.BlsG2Affine.X86ChildBounds
import Proofs.BlsG2Affine.X86InverseStage

namespace Crypto.BlsG2Affine.X86_64

variable [FeatureProfile]
open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView platformState savedReg)
open Crypto.BlsFp2Inverse.X86_64 (limbs_view)
open Crypto.BlsFp2Add (Coefficients)
open Crypto.BlsFp6MulV (representative)

structure ShortResult {base : Val} (c : Invocation base) (s t : Cpu) (site : Site)
    (trace : List Event) : Prop where
  path : Path c.cpu c.authority s trace t
  context : Context c.cpu t
  value : read (layout c.cpu) t.mem site.destination = site.operation.evaluate (read (layout c.cpu) s.mem)
  outside : ∀ p, ¬(layout c.cpu).child.Contains p →
    ¬(site.destination.area (layout c.cpu)).Contains p → (byteView t.mem).cells p = (byteView s.mem).cells p
  returns : t.rip = s.mem.readSize .q (s.regs.get .rsp)
  stack : t.regs.get .rsp = s.regs.get .rsp + 8#64
  kept : ∀ i : Fin 6, t.regs.get (savedReg i) = s.regs.get (savedReg i)
  live : t.ms = none

theorem ShortResult.direct {base : Val} {c : Invocation base} {s t : Cpu} {site : Site} {trace : List Event}
    (child : ShortResult c s t site trace) (dst : site.destination = site.output) (span : afterBytes site = 0) : ChildResult c s t site trace := by
  refine ⟨child.path, child.context, ⟨dst ▸ child.value, child.value, ?_⟩, (fun p nc no _ => child.outside p nc (dst ▸ no)),
    (by simpa only [span, (show BitVec.ofNat 64 0 = 0#64 from rfl), BitVec.add_zero] using child.returns), child.stack, child.kept, child.live⟩
  intro op _ apart
  exact preserved_read (valid_layout c) apart.symm child.outside

theorem read_coefficients (l : Layout) (m : Mem) (op : Operand) :
    (BlsFp2Mul.coeffs (byteView m) (op.address l)).values = read l m op := by
  unfold BlsFp2Mul.coeffs Coefficients.values read
  dsimp only
  rw [limbs_view, limbs_view]

theorem coefficients_bytes (coeffs : Coefficients) : representative coeffs.bytes = coeffs.values := by
  simp only [representative, Coefficients.bytes, Coefficients.values, BlsFpNeg.ofLE_words]

theorem cells_agree {m n : Mem} {p : Val} (h : m.read p = n.read p) :
    (byteView m).cells p = (byteView n).cells p := by
  simp only [byteView, Arm64.Memory.ofFn, h]

end Crypto.BlsG2Affine.X86_64
