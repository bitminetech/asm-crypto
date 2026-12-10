import Proofs.BlsG1Uncompress.ARMThroughCube
import Proofs.BlsFpAdd.ARMStandardEqual

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

namespace Crypto.BlsG1Uncompress.ARM64

open Arm64 (State)
open Crypto.Baseline
open Crypto.ARM64.Imported (InstructionObservation caller_region_read caller_region_write runDecoded)
open Crypto.ARM64.Linked (LinkedExecution replay_linked)
open Crypto.AES128CTR.ARM64 (decoded_register_frame)
open Crypto.BlsFpNeg (FieldElement Words modulus ofLE_words)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.Poly1305.ARM64 (fragment_replay checkStraightLine checkStraightLine_permitted)
open EthLib.Base.ByteOrder (ofLE toLE ofLE_toLE toLE_ofLE)

private theorem add_where {base : Address} {s : State}
    (site : s.pc = base + BitVec.ofNat 64 CallSite.add.start) :
    CallSite.add.second s = (literalArea base .four).base := by
  change s.pc + BitVec.ofNat 64 (arm64FourDelta - 0x130) = base + BitVec.ofNat 64 arm64FourDelta
  rw [site, BitVec.add_assoc, ← BitVec.ofNat_add]
  rfl

structure AddGeometry (base : Address) (origin entry : State) : Prop where
  left : entry.readReg64 .x0 = (yArea origin).base
  right : entry.readReg64 .x1 = (literalArea base .four).base
  output : entry.readReg64 .x2 = (rhsArea origin).base

theorem add_geometry {base : Address} {origin s : State} (cur : Cursor base origin s CallSite.add.start) :
    AddGeometry base origin (entered .add s) := by
  have transfer := entered_effect .add base s cur.pc
  have arg : s.sp + 144 = (rhsArea origin).base := by
    rw [cur.stack, rhs_base]
    rfl
  have input : s.sp + 48 = (yArea origin).base := by
    rw [cur.stack, y_base]
    rfl
  exact ⟨transfer.first.trans input, transfer.second.trans (add_where cur.pc), transfer.third.trans arg⟩

private theorem word_fits (i : Fin 6) : i.val * 8 + 8 ≤ 48 := by
  have bound := i.isLt
  omega

def fourValue : Nat := 4 * 2 ^ 384 % modulus

set_option maxRecDepth 18000 in
theorem add_inputs {base : Address} (c : Invocation base) {entry : State}
    (atEntry : entry.pc = addAt base) (geo : AddGeometry base c.cpu entry) (ctx : Context base c.cpu entry)
    (number : (readWords entry.mem (yArea c.cpu).base).value < modulus) :
    Crypto.BlsFpAdd.ARM64.Standard.Operands (runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves entry) := by
  have rhsValid := local_valid c 1280 48 (by decide)
  have yValid := local_valid c 1184 48 (by decide)
  obtain ⟨r0, r1, r2, lr, mem, sp, live, pc⟩ := Crypto.BlsFpAdd.ARM64.Standard.prefix_effect entry
  have fourValid := c.validLiteral .four
  have primeValid := c.validLiteral .addModulus
  have primeStart : Crypto.BlsFpAdd.ARM64.Standard.constantAddr (runDecoded Crypto.BlsFpAdd.ARM64.Standard.entryMoves entry) = (literalArea base .addModulus).base := by
    simp [Crypto.BlsFpAdd.ARM64.Standard.constantAddr, pc, atEntry, literalArea, Crypto.BlsFpAdd.ARM64.Standard.modulusRegion, Crypto.BlsFpAdd.StandardImage.arm64ModulusOffset, BitVec.add_assoc]
  have readable (p : Address) (held : (yArea c.cpu).Contains p) : entry.mem.canRead p 1 = true :=
    ctx.read p (c.readFrame p (local_inside c 1184 48 (by decide) held))
  have writable (p : Address) (held : (rhsArea c.cpu).Contains p) : entry.mem.canWrite p 1 = true :=
    ctx.write p (c.writeFrame p (local_inside c 1280 48 (by decide) held))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    rw [mem, r1, geo.left]
    exact caller_region_read _ _ yValid readable _ _ (word_fits i)
  · intro i
    rw [mem, r2, geo.right]
    exact caller_region_read _ _ fourValid (fun p h => ctx.read p (c.readLiteral .four p h)) _ _ (word_fits i)
  · intro i
    rw [primeStart]
    exact caller_region_read _ _ primeValid (fun p h => ctx.read p (c.readLiteral .addModulus p h)) _ _ (word_fits i)
  · rw [mem, primeStart, ctx.literal_words c .addModulus (Nat.le_refl 48)]
    exact c.constants.directModulus .addModulus (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self)))
  · intro i
    rw [mem, r0, geo.output]
    exact caller_region_write _ _ rhsValid writable _ _ (word_fits i)
  · rw [mem, r1, geo.left]
    exact number
  · rw [mem, r2, geo.right, ctx.literal_words c .four (Nat.le_refl 48), c.constants.four]
    exact Nat.mod_lt _ (by decide +kernel)


end Crypto.BlsG1Uncompress.ARM64
