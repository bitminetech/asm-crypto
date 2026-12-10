import Proofs.BlsG1Mul.RISCVStandardEntryLiteral
import Proofs.BlsG1Mul.RISCVStandardAddAnchorFacts

namespace Crypto.BlsG1Mul.Standard.RISCV64
open Crypto.RISCV64 (CPU)
open Crypto.RISCV64.Linked (Replay)
open Crypto.Baseline (Region)
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsG1Add.Standard.RISCV64 (WriteWindow poolRegion oneRegion extent)
open Crypto.BlsFp12Conjugate (slice_inside)

attribute [local irreducible] Crypto.BlsG1MulProfileImage.riscvInstructions
  Crypto.X25519.Invert.RISCV64.execute doubleBase addBase chosen

set_option maxRecDepth 16000
set_option maxHeartbeats 5000000

structure EntryOutput (base : BitVec 64) (s : CPU) : Prop where
  valid : (pointRegion (s.reg 12#5)).Valid
  aligned : (s.reg 12#5).toNat % 8 = 0
  writable : WriteWindow (pointRegion (s.reg 12#5)) s.mem
  stackAway : (entryStack s).Disjoint (pointRegion (s.reg 12#5))
  literalAway : (pointRegion (s.reg 12#5)).Disjoint (entryLiteral s)
  poolAway : ∀ op, (pointRegion (s.reg 12#5)).Disjoint (poolRegion ({s with pc := base} : CPU) op)
  oneAway : (pointRegion (s.reg 12#5)).Disjoint (oneRegion ({s with pc := base} : CPU))
  codeAway : ∀ r, (pointRegion (s.reg 12#5)).Disjoint (extent ({s with pc := base} : CPU) r)

theorem captured_output_at_pc (base : BitVec 64) (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (output : (captured s).reg 9#5 = s.reg 12#5)
    (literal : (captured s).reg 21#5 = (entryLiteral s).base)
    (valid : (entryStack s).Valid) (res : EntryOutput base s) :
    FinalOutputResources ({captured s with pc := base} : CPU) := by
  let t : CPU := {captured s with pc := base}
  let old : CPU := {s with pc := base}
  have t9 : t.reg 9#5 = s.reg 12#5 := (generic_reg (captured s) base _).trans output
  have t21 : t.reg 21#5 = (entryLiteral s).base := (generic_reg (captured s) base _).trans literal
  have tmem : t.mem = (captured s).mem := generic_mem (captured s) base
  have active : activeStack t = activeStack (captured s) := by unfold activeStack; rw [generic_reg]
  have lit : literalRegion t = entryLiteral s := by unfold literalRegion entryLiteral; rw [t21]; rfl
  have region (op) : poolRegion t op = poolRegion old op := by
    cases op <;> simp only [poolRegion, t, old]
  have one : oneRegion t = oneRegion old := by simp only [oneRegion, t, old]
  have code (r) : extent t r = extent old r := by
    cases r <;> simp only [extent, Crypto.BlsG1Add.Standard.RISCV64.Image.addr, t, old]
  have inside (p) (hit : (activeStack (captured s)).Contains p) : (entryStack s).Contains p := by
    rw [core_slice s (captured s) stack] at hit
    exact slice_inside _ _ _ valid (by change _ ≤ 2048; decide) (by decide) p hit
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [t9]; exact res.valid
  · rw [t9]; exact res.aligned
  · intro i aligned fits
    rw [t9, tmem]
    exact path.keeps_access _ (res.writable i aligned fits)
  · rw [active, t9]
    intro p both
    exact res.stackAway p ⟨inside p both.1, both.2⟩
  · rw [t9, lit]; exact res.literalAway
  · intro op; rw [t9, region]; exact res.poolAway op
  · rw [t9, one]; exact res.oneAway
  · intro r; rw [t9, code]; exact res.codeAway r

theorem captured_output (s : CPU) {events}
    (path : Replay (imagesAt s) s events (captured s))
    (stack : (captured s).reg 2#5 = s.reg 2#5 - 544#64)
    (output : (captured s).reg 9#5 = s.reg 12#5)
    (literal : (captured s).reg 21#5 = (entryLiteral s).base)
    (valid : (entryStack s).Valid) (res : EntryOutput (addBase s.pc) s) :
    FinalOutputResources (addAnchor s (captured s)) :=
  captured_output_at_pc (addBase s.pc) s path stack output literal valid res

#print axioms captured_output
end Crypto.BlsG1Mul.Standard.RISCV64
