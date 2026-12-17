import Proofs.BlsG2Uncompress.RISCVSignView

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

namespace Crypto.BlsG2Uncompress.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Poly1305.RISCV64 (PublicFlow CodeGrants)
open Crypto.BlsFpNeg (FieldElement)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp2Add (Element)
open Crypto.BlsG2Uncompress.ARM64 (readMemoryBytes)

variable {base : Addr} {s t a b u v : CPU} {high : Bool} {events : List (List Access)}


open Crypto.BlsFp2SignBit.RISCV64.StandardCall
open Crypto.BlsFp6Mul.RISCV64 (view view_register restricted_read64)
open Crypto.BlsFpMul.RISCV64 (readLimbs)

structure SignCall (base : Addr) (s : CPU) (ev : List (List Access)) (t : CPU) : Prop extends
    ArithmeticFrame s t (scope base s) where
  path : LinkedRun base s ev t
  word : t.mem.read64 (s.reg 11#5) =
    Crypto.BlsFp2SignBit.reference (readWords s.mem (s.reg 10#5)).bytes
      (readWords s.mem (s.reg 10#5 + 48#64)).bytes

theorem sign_result (c : AmbientInvocation base) {first last x y p l q r}
    (path : Path (signView c) first last x y p l q r) :
    ∃ out, SignCall base c.cpu (Crypto.BlsFp2SignBit.RISCV64.StandardCall.events
      (signView c) first x y p l q r) out := by
  obtain ⟨out, run, seen, outside⟩ := sign_restore path.replay c.cpu (sign_view_cpu c)
  have reg (i : Crypto.RISCV64.Reg) : out.reg i = (finished last).reg i := by rw [seen, view_register]
  have pc : (finished last).pc = out.pc := by rw [seen]; rfl
  have anchors : Anchored c.cpu out :=
    ⟨(reg _).trans path.result.sp, (reg _).trans (path.result.saved 2),
      (reg _).trans (path.result.saved 3), (reg _).trans (path.result.saved 4)⟩
  refine ⟨out, ⟨pc.symm.trans path.result.pc, (reg _).trans path.result.status, anchors,
    fun i hi => (reg _).trans (path.fixed i hi), sign_stable run, outside⟩, run, ?_⟩
  have answer := path.result.word
  rw [seen, sign_view_cpu] at answer
  have lo : (Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient c.cpu false).base = c.cpu.reg 10#5 := by
    change c.cpu.reg 10#5 + 0#64 = _
    rw [BitVec.add_zero]
  have hi : (Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient c.cpu true).base = c.cpu.reg 10#5 + 48#64 :=
    rfl
  have result : out.mem.read64 (outputRegion c.cpu).base =
      Crypto.BlsFp2SignBit.reference
        (readLimbs c.cpu.mem (Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient c.cpu false).base).bytes
        (readLimbs c.cpu.mem (Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient c.cpu true).base).bytes := by
    simpa [restricted_read64, readLimbs, Crypto.BlsFp2SignBit.RISCV64.StandardCall.coefficient,
      inputRegion, outputRegion] using answer
  rw [lo, hi] at result
  exact result

theorem sign_call_pair (c d : AmbientInvocation base)
    (sp : c.cpu.reg 2#5 = d.cpu.reg 2#5)
    (src : c.cpu.reg 10#5 = d.cpu.reg 10#5) (dst : c.cpu.reg 11#5 = d.cpu.reg 11#5)
    (link : c.cpu.reg 1#5 = d.cpu.reg 1#5) :
    ∃ ev u v, ev.length ≤ stepBound ∧ SignCall base c.cpu ev u ∧ SignCall base d.cpu ev v := by
  have same : SamePublic (signView c) (signView d) := ⟨sp, src, dst, link⟩
  obtain ⟨_, _, _, _, _, _, _, _, first⟩ := native_path (signView c)
  obtain ⟨_, _, _, _, _, _, _, _, last⟩ := native_path (signView d)
  have eq := public_trace same first last
  obtain ⟨u, a⟩ := sign_result c first
  obtain ⟨v, b⟩ := sign_result d last
  rw [← eq] at b
  exact ⟨_, u, v, first.length_le, a, b⟩

#print axioms sign_result
#print axioms sign_call_pair

end Crypto.BlsG2Uncompress.RISCV64
