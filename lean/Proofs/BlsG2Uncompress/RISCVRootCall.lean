import Proofs.BlsG2Uncompress.RISCVRootWalk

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


open Crypto.BlsFp2Sqrt.RISCV64
open Crypto.BlsFp6Mul.RISCV64 (view view_register)

structure RootCall (base : Addr) (s : CPU) (events : List (List Access)) (t : CPU) : Prop where
  path : FullPath base s events t
  walk : Walk s events t
  pc : t.pc = s.reg 1#5
  status : t.reg 10#5 = if (BlsFp2Sqrt.reference (readFp2 s.mem (s.reg 10#5)).bytes).isSome then 0#64 else 10#64
  value : ∀ result, BlsFp2Sqrt.reference (readFp2 s.mem (s.reg 10#5)).bytes = some result →
    (readFp2 t.mem (s.reg 11#5)).bytes = packed result
  anchors : Anchored s t
  fixed : Fixed s t
  outside : ∀ p, ¬(scope base s).exclusive p → t.mem.cells p = s.mem.cells p

theorem root_result (c : Resources base) (path : Native (clipped c) (clipped c).cpu events t)
    (effect : CallResult (clipped c) t) : ∃ out, RootCall base c.cpu events out := by
  let sc := scope base c.cpu
  obtain ⟨out, replay, walk, seen, frame⟩ :=
    restore_root_walk c path (show (clipped c).cpu = view sc c.cpu from rfl) (.refl _)
  have reg (r : Crypto.RISCV64.Reg) : out.reg r = t.reg r :=
    (view_register _ _ _).symm.trans (congrArg (fun q : CPU => q.reg r) seen.symm)
  have input : inputValue (clipped c).cpu = (readFp2 c.cpu.mem (c.cpu.reg 10#5)).bytes :=
    view_input sc c.cpu
  refine ⟨out, replay, walk, (congrArg CPU.pc seen).symm.trans effect.pc, ?_, ?_,
    ⟨(reg _).trans effect.stack, (reg _).trans (effect.saved 2), (reg _).trans (effect.saved 3),
      (reg _).trans (effect.saved 4)⟩, ?_, frame⟩
  · rw [reg, effect.status, accepted, input]
  · intro result found
    have value := effect.value result (by rw [input]; exact found)
    rw [seen] at value
    change (BlsFp2Mul.coeffs (view sc out).mem (c.cpu.reg 11#5)).values = result at value
    rw [view_fp2] at value
    exact bytes_of_values value
  · intro r hr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
    exact (reg r).trans (effect.platform r hr)

theorem run_root_pair (c d : Resources base) (share : Shared c d) :
    ∃ ev u v, ev.length ≤ instructionBound ∧ RootCall base c.cpu ev u ∧ RootCall base d.cpu ev v := by
  have same : SamePublic (clipped c) (clipped d) := by
    refine ⟨share.input, share.output, share.stack, share.link, ?_⟩
    change accepted (view (scope base c.cpu) c.cpu) = accepted (view (scope base d.cpu) d.cpu)
    simpa only [accepted, view_input] using share.status
  obtain ⟨_, _, ev, n, pa, pb, ra, rb⟩ := whole_pair same
  obtain ⟨u, x⟩ := root_result c pa ra
  obtain ⟨v, y⟩ := root_result d pb rb
  exact ⟨ev, u, v, n, x, y⟩

#print axioms root_result
#print axioms run_root_pair

end Crypto.BlsG2Uncompress.RISCV64
