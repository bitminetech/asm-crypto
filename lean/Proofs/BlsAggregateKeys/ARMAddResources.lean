import Proofs.BlsAggregateKeys.ARMAddEntry

namespace Crypto.BlsAggregateKeys.ARM64

open Arm64 (State)
open Crypto.Baseline (Region)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsG1Uncompress.ARM64 (words_of_same_cells word_of_same_cells)
open Crypto.BlsG1AddAffine (inputRegion source)
open Crypto.BlsG1AddAffine.ARM64 (ImagesLoaded imageRegion constantPool onePool stackRegion)
open Crypto.BlsG1AddAffine.ARM64.Ambient (Call)
open Crypto.BlsFp2Inverse.ARM64 (keeps_read keeps_write)
open Crypto.BlsG1Double (pointRegion)
open EthLib.Cryptography.Bls (Fp G1 BLSPubkey)

set_option maxRecDepth 18000
set_option maxHeartbeats 5200000

def addShared (base p : Address) :=
  (∃ image, (imageRegion base image).Contains p) ∨
    (∃ op, (constantPool base op).Contains p) ∨ (onePool base).Contains p

structure AdditionImage (base : Address) (s : State) : Prop where
  code : ImagesLoaded base s
  codeValid : ∀ image, (imageRegion base image).Valid
  poolValid : ∀ op, (constantPool base op).Valid
  oneValid : (onePool base).Valid
  apart : ∀ x, (layoutAt s).area.Contains x → ¬addShared base x
  readPool : ∀ op x, (constantPool base op).Contains x → s.mem.canRead x 1 = true
  readOne : ∀ x, (onePool base).Contains x → s.mem.canRead x 1 = true
  readStack : ∀ x, (layoutAt s).area.Contains x → s.mem.canRead x 1 = true
  writeStack : ∀ x, (layoutAt s).area.Contains x → s.mem.canWrite x 1 = true
  modulusMatches : ∀ op, readWords s.mem (constantPool base op).base = modulusWords
  oneMatches : (readWords s.mem (onePool base).base).value = 2^384 % modulus
  inverseMatches : s.mem.read64 ((constantPool base .mul).base + 48#64) = BitVec.ofNat 64 Crypto.BlsFpMul.negInverse
  alignedCode : base.toNat % 4 = 0
  aligned : s.spAligned = true
  entry : s.pc.toNat % 4 = 0

variable {s t : State} {i : Nat} {k : BLSPubkey} {p q : G1 Fp}

theorem Adding.areas_at (h : Adding s i k p q t) :
    AddRegions (layoutAt s) 288 (stackRegion t) (BlsG1AddAffine.ARM64.layout t) := by
  have eq : stackRegion t = addStack s := by
    rw [stackRegion,h.active.stack,add_area];rfl
  rw [eq];exact h.areas

theorem Adding.admit (h : Adding s i k p q t) (r : AdditionImage (addBase s.pc) s) :
    ∃ c : Call (addBase s.pc), c.cpu = t := by
  let base := addBase s.pc
  obtain ⟨_,run⟩ := h.active.path
  have a := h.areas_at
  have stable (x : Address) (hit : addShared base x) : t.mem.cells x = s.mem.cells x := by
    have away : ¬(layoutAt s).area.Contains x := fun live => r.apart x live hit
    exact (h.active.memory.outside a.good x away).trans ((saved_frame s a.good).outside a.good x away)
  have reads {x} (g : s.mem.canRead x 1 = true) := keeps_read run _ _ g
  have writes {x} (g : s.mem.canWrite x 1 = true) := keeps_write run _ _ g
  have stack (x) (hit : (stackRegion t).Contains x) := r.apart x (a.stack_area _ hit)
  have out (x) (hit : (pointRegion (BlsG1AddAffine.ARM64.layout t).destination).Contains x) :=
    r.apart x (a.output_area _ hit)
  have pool op x (hit : (constantPool base op).Contains x) : t.mem.cells x = s.mem.cells x :=
    stable x (.inr (.inl ⟨op,hit⟩))
  have aligned : t.spAligned = true := by
    apply beq_iff_eq.mpr
    rw [h.active.stack]
    exact BlsG1Double.ARM64.aligned_sub _ 528#64 (beq_iff_eq.mp r.aligned) (by decide)
  have low : (layoutAt s).low.toNat % 8 = 0 := by
    have sp : t.sp = (layoutAt s).low := h.active.stack
    have mask : t.sp &&& 15#64 = 0#64 := beq_iff_eq.mp aligned
    rw [← sp]
    have masked := congrArg BitVec.toNat mask
    rw [BitVec.toNat_and] at masked
    change t.sp.toNat &&& (2^4-1) = 0 at masked
    rw [Nat.and_two_pow_sub_one_eq_mod] at masked
    omega
  have link : (t.readReg64 .lr).toNat % 4 = 0 := by
    rw [h.link,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64),Nat.add_mod,r.entry]
    decide
  refine ⟨{
    cpu := t, pc := h.pc, live := h.active.live, code := fun j => run.keeps_code (r.code j)
    codeValid := r.codeValid, poolValid := r.poolValid, oneValid := r.oneValid
    stackValid := a.stack, sourceValid := a.source_valid, outputValid := a.dest_valid
    disjoint := a.apart, stackSource := a.stack_source, stackOutput := a.stack_output
    stackPool := fun op x u => stack x u.1 (.inr (.inl ⟨op,u.2⟩))
    stackOne := fun x u => stack x u.1 (.inr (.inr u.2))
    stackCode := fun j x u => stack x u.1 (.inl ⟨j,u.2⟩)
    outPool := fun op x u => out x u.1 (.inr (.inl ⟨op,u.2⟩))
    outOne := fun x u => out x u.1 (.inr (.inr u.2))
    outCode := fun j x u => out x u.1 (.inl ⟨j,u.2⟩)
    readSource := fun side x u => reads (r.readStack x (a.input_area side _ u))
    readPool := fun op x u => reads (r.readPool op x u)
    readOne := fun x u => reads (r.readOne x u)
    readStack := fun x u => reads (r.readStack x (a.stack_area x u))
    writeStack := fun x u => writes (r.writeStack x (a.stack_area x u))
    writeOutput := fun x u => writes (r.writeStack x (a.output_area x u))
    aligned := aligned, alignedReturn := link, alignedSource := ?_, alignedOutput := ?_
    canonical := h.operands.bounded, modulusMatches := ?_, oneMatches := ?_, inverseMatches := ?_
    alignedCode := r.alignedCode, curveFirst := h.operands.curves.1, curveSecond := h.operands.curves.2
  },rfl⟩
  · intro side
    cases side
    · change (BlsG1AddAffine.ARM64.layout t).first.toNat % 8 = 0
      rw [a.first];exact low
    · change (BlsG1AddAffine.ARM64.layout t).second.toNat % 8 = 0
      rw [a.second,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,low];decide
  · rw [a.destination,BitVec.toNat_add,Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2^64),Nat.add_mod,low];decide
  · intro op
    exact (words_of_same_cells _ (r.poolValid op)
      (by cases op <;> exact of_decide_eq_true rfl) (pool op)).trans (r.modulusMatches op)
  · rw [words_of_same_cells _ r.oneValid (by change 48 ≤ 48;decide) (fun x v => stable x (.inr (.inr v)))]
    exact r.oneMatches
  · exact (word_of_same_cells _ (r.poolValid .mul) 48 (of_decide_eq_true rfl)
      (pool .mul)).trans r.inverseMatches

end Crypto.BlsAggregateKeys.ARM64
