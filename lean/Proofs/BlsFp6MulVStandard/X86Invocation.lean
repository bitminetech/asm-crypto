import Proofs.BlsFp6MulVStandard.X86ChildMemory
import Proofs.BlsFp2MulNrStandard.X86ChildResources

namespace Crypto.BlsFp6MulVStandard.X86_64

open X86 Crypto.Baseline
open Crypto.BlsFp6Neg (fullRegion)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside slices_disjoint)
open Crypto.BlsFp2MulNrStandard.X86_64
  (Call left dst outerLink frame wrapperRegion scalarRegion pool bytes imageBytes childBase lane
    lane_member wrapper_code_size words_same)
open Crypto.X86_64 (byteView)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.P256.ModAdd.X86_64 (loaded)
open Crypto.BlsFpNeg (modulus modulusWords)
open Crypto.BlsFpNeg.X86_64 (memoryWords)

set_option maxRecDepth 16000
set_option maxHeartbeats 3000000

def modulusPool (sha : Bool) (s : Cpu) (hi : Bool) := pool sha (callee sha s.rip) hi

structure AuthorityInputs (sha : Bool) (s : Cpu) (a : Authority) where
  alive : s.ms = none
  inputExtent : (fullRegion (input s)).Valid
  stackExtent : (stack s).Valid
  stackNoWrap : 192 ≤ (s.regs.get .rsp).toNat
  alignSP : (s.regs.get .rsp).toNat % 16 = 8
  alignInput : (input s).toNat % 8 = 0
  linkCanonical : canonical (resume s.rip) = true
  childExtent : (wrapperRegion (callee sha s.rip)).Valid
  scalarExtent : ∀ hi, (scalarRegion sha (callee sha s.rip) hi).Valid
  poolExtent : ∀ hi, (modulusPool sha s hi).Valid
  stackInput : (stack s).Disjoint (fullRegion (input s))
  stackChild : (stack s).Disjoint (wrapperRegion (callee sha s.rip))
  stackScalar : ∀ hi, (stack s).Disjoint (scalarRegion sha (callee sha s.rip) hi)
  stackPool : ∀ hi, (stack s).Disjoint (modulusPool sha s hi)
  childLoaded : loaded (bytes sha) (callee sha s.rip) s
  scalarLoaded : ∀ hi, loaded (imageBytes sha (if hi then .add else .sub))
    (childBase sha (callee sha s.rip) hi) s
  readInput : ∀ p, (fullRegion (input s)).Contains p → canonical p = true ∧ a.readable p
  readPool : ∀ hi p, (modulusPool sha s hi).Contains p → canonical p = true ∧ a.readable p
  execChild : ∀ p, (wrapperRegion (callee sha s.rip)).Contains p → canonical p = true ∧ a.executable p
  execScalar : ∀ hi p, (scalarRegion sha (callee sha s.rip) hi).Contains p → canonical p = true ∧ a.executable p
  readStack : ∀ p, (stack s).Contains p → canonical p = true ∧ a.readable p
  writeStack : ∀ p, (stack s).Contains p → canonical p = true ∧ a.writable p
  modulusMatches : ∀ hi, memoryWords s (modulusPool sha s hi).base = modulusWords
  canonicalLeft : ∀ hi, (memoryWords s (lane (slice (fullRegion (input s)) 192 96) hi).base).value < modulus

private theorem loaded_transfer (s t : Cpu) (chunks : List (Array UInt8)) (r : Region)
    (extent : r.Valid) (length : r.bytes = Crypto.Keccak256.byteLength chunks)
    (same : ∀ q, r.Contains q → t.mem.read q = s.mem.read q)
    (code : loaded chunks r.base s) : loaded chunks r.base t := by
  intro off fit
  have h := same _ (caller_region_contains_offset r extent off (length.symm ▸ fit))
  exact (congrArg UInt8.ofBitVec h).trans (code off fit)

private def childCallAt (sha : Bool) (s t : Cpu) (a : Authority) (c : AuthorityInputs sha s a)
    (pc : t.rip = callee sha s.rip) (live : t.ms = none)
    (sp : t.regs.get .rsp = temporary s - 8#64)
    (src : left t = slice (fullRegion (input s)) 192 96) (out : dst t = scratch s)
    (work : Crypto.BlsFp2MulNrStandard.X86_64.frame t = fp2Frame s)
    (link : Crypto.BlsFp2MulNrStandard.X86_64.outerLink t = fp2Link s)
    (ret : t.mem.readSize .q (Crypto.BlsFp2MulNrStandard.X86_64.outerLink t).base = resume s.rip)
    (unchanged : ∀ p, ¬ (stack s).Contains p → t.mem.read p = s.mem.read p) :
    Call sha (callee sha s.rip) := by
  set high := slice (fullRegion (input s)) 192 96
  have hiValid : high.Valid := slice_valid _ 192 96 c.inputExtent (by change 192 + 96 ≤ 288; decide) (by decide)
  have insideHi p := slice_inside (fullRegion (input s)) 192 96 c.inputExtent (by change 192 + 96 ≤ 288; decide) (by decide) p
  have insideOut p := slice_inside (stack s) 40 96 c.stackExtent (by change 40 + 96 ≤ 192; decide) (by decide) p
  have insideWork p := slice_inside (stack s) 0 32 c.stackExtent (by change 0 + 32 ≤ 192; decide) (by decide) p
  have insideLink p := slice_inside (stack s) 32 8 c.stackExtent (by change 32 + 8 ≤ 192; decide) (by decide) p
  have spNat : (t.regs.get .rsp).toNat = (s.regs.get .rsp).toNat - 160 := by
    rw [sp, temporary, BitVec.sub_sub]
    exact BitVec.toNat_sub_of_le (BitVec.le_def.mpr (by change 160 ≤ _; have := c.stackNoWrap; omega))
  have modulusLen (hi : Bool) : (modulusPool sha s hi).bytes = 48 := by cases hi <;> rfl
  have childLength : (wrapperRegion (callee sha s.rip)).bytes = Crypto.Keccak256.byteLength (bytes sha) :=
    (wrapper_code_size sha).symm
  have scalarLength (hi : Bool) : (scalarRegion sha (callee sha s.rip) hi).bytes =
      Crypto.Keccak256.byteLength (imageBytes sha (if hi then .add else .sub)) := by
    cases sha <;> cases hi
    · change 195 = Crypto.Keccak256.byteLength (imageBytes false .sub); decide +kernel
    · change 185 = Crypto.Keccak256.byteLength (imageBytes false .add); decide +kernel
    · change 195 = Crypto.Keccak256.byteLength (imageBytes true .sub); decide +kernel
    · change 185 = Crypto.Keccak256.byteLength (imageBytes true .add); decide +kernel
  have scalarBase (hi : Bool) : (scalarRegion sha (callee sha s.rip) hi).base =
      childBase sha (callee sha s.rip) hi := by cases hi <;> rfl
  have scalarLoaded (hi : Bool) := loaded_transfer s t _ _ (c.scalarExtent hi) (scalarLength hi)
    (fun p h => unchanged p (fun hit => c.stackScalar hi p ⟨hit,h⟩))
    (by rw [scalarBase]; exact c.scalarLoaded hi)
  refine {
    cpu := t, authority := a, pc := pc, live := live,
    wrapperExtent := c.childExtent, scalarExtent := c.scalarExtent, poolExtent := c.poolExtent,
    execWrapper := c.execChild, execScalar := c.execScalar, readPool := c.readPool,
    wrapperLoaded := loaded_transfer s t _ _ c.childExtent childLength
      (fun p h => unchanged p (fun hit => c.stackChild p ⟨hit,h⟩)) c.childLoaded,
    scalarLoaded := fun hi => scalarBase hi ▸ scalarLoaded hi,
    stackExtent := work.symm ▸ slice_valid _ 0 32 c.stackExtent (by change 0 + 32 ≤ 192; decide) (by decide),
    leftExtent := src.symm ▸ hiValid,
    dstExtent := out.symm ▸ slice_valid _ 40 96 c.stackExtent (by change 40 + 96 ≤ 192; decide) (by decide),
    linkExtent := link.symm ▸ slice_valid _ 32 8 c.stackExtent (by change 32 + 8 ≤ 192; decide) (by decide),
    stackNoWrap := by rw [spNat]; have := c.stackNoWrap; omega,
    alignedSP := by rw [spNat]; have := c.stackNoWrap; have := c.alignSP; omega,
    alignedLeft := ?_, alignedOut := ?_, canonicalReturn := ret.symm ▸ c.linkCanonical,
    outputLeft := ?_, outputWrapper := ?_, outputScalar := ?_, outputPool := ?_, outputLink := ?_,
    stackLeft := ?_, stackDst := ?_, stackWrapper := ?_, stackScalar := ?_, stackPool := ?_, stackLink := ?_,
    readLeft := ?_, readOut := ?_, readFrame := ?_, readLink := ?_, writeFrame := ?_, writeOut := ?_,
    modulusMatches := fun hi => (words_same s t _ (modulusLen hi) (c.poolExtent hi)
      (fun p h => unchanged p (fun hit => c.stackPool hi p ⟨hit,h⟩))).trans (c.modulusMatches hi),
    canonicalLeft := ?_ }
  · rw [src]
    change ((input s + 192#64).toNat % 8) = 0
    rw [BitVec.toNat_add, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64), Nat.add_mod, c.alignInput]
    decide
  · rw [out, scratch_base]
    have fit : 152#64 ≤ s.regs.get .rsp := BitVec.le_def.mpr (by change 152 ≤ _; have := c.stackNoWrap; omega)
    rw [temporary, BitVec.toNat_sub_of_le fit]
    have := c.alignSP
    have := c.stackNoWrap
    change ((s.regs.get .rsp).toNat - 152) % 8 = 0
    omega
  · rw [out, src]
    exact fun q ⟨h,g⟩ => c.stackInput q ⟨insideOut q h, insideHi q g⟩
  · rw [out]
    exact fun q ⟨h,g⟩ => c.stackChild q ⟨insideOut q h,g⟩
  · intro hi
    rw [out]
    exact fun q ⟨h,g⟩ => c.stackScalar hi q ⟨insideOut q h,g⟩
  · intro hi
    rw [out]
    exact fun q ⟨h,g⟩ => c.stackPool hi q ⟨insideOut q h,g⟩
  · rw [out, link]
    exact fun q ⟨h,g⟩ => slices_disjoint _ 32 8 40 96 c.stackExtent
      (by decide) (by change 40 + 96 ≤ 192; decide) (by decide) (by decide) q ⟨g,h⟩
  · rw [work, src]
    exact fun q ⟨h,g⟩ => c.stackInput q ⟨insideWork q h, insideHi q g⟩
  · rw [work, out]
    exact slices_disjoint _ 0 32 40 96 c.stackExtent (by decide) (by change 40 + 96 ≤ 192; decide) (by decide) (by decide)
  · rw [work]
    exact fun q ⟨h,g⟩ => c.stackChild q ⟨insideWork q h,g⟩
  · intro hi
    rw [work]
    exact fun q ⟨h,g⟩ => c.stackScalar hi q ⟨insideWork q h,g⟩
  · intro hi
    rw [work]
    exact fun q ⟨h,g⟩ => c.stackPool hi q ⟨insideWork q h,g⟩
  · rw [work, link]
    exact slices_disjoint _ 0 32 32 8 c.stackExtent (by decide) (by change 32 + 8 ≤ 192; decide) (by decide) (by decide)
  · rw [src]
    exact fun q h => c.readInput q (insideHi q h)
  · rw [out]
    exact fun q h => c.readStack q (insideOut q (lane_member rfl
      (slice_valid _ 40 96 c.stackExtent (by change 40 + 96 ≤ 192; decide) (by decide)) h))
  · rw [work]
    exact fun q h => c.readStack q (insideWork q h)
  · rw [link]
    exact fun q h => c.readStack q (insideLink q h)
  · rw [work]
    exact fun q h => c.writeStack q (insideWork q h)
  · rw [out]
    exact fun q h => c.writeStack q (insideOut q h)
  · intro hi
    rw [src]
    have fit := Crypto.BlsFp2MulNrStandard.X86_64.lane_valid rfl hiValid hi
    have same := words_same s t (lane high hi) rfl fit fun q h =>
      unchanged q (fun touched => c.stackInput q ⟨touched, insideHi q (lane_member rfl hiValid h)⟩)
    rw [same]
    exact c.canonicalLeft hi

private theorem child_pointers (sha : Bool) (s : Cpu) (p : Prepared s (arguments s)) :
    (child sha s).rip = callee sha s.rip ∧ (child sha s).ms = none ∧
      (child sha s).regs.get .rsp = temporary s - 8#64 := by
  constructor
  · rfl
  constructor
  · exact p.live
  · rw [child, entered, Regs.get_set_same, p.rsp]

def childCall (sha : Bool) (s : Cpu) (a : Authority) (c : AuthorityInputs sha s a) : Call sha (callee sha s.rip) := by
  have p := prepared s c.alive
  have atChild := child_pointers sha s p
  exact childCallAt sha s (child sha s) a c atChild.1 atChild.2.1 atChild.2.2
    (child_input sha s p) (child_out sha s p) (child_stack sha s p) (child_link sha s p)
    (called_return sha s) (fun q h => by
      have eq := before_child_outside sha s c.stackExtent p q h
      change some (none, (child sha s).mem.read q) = some (none, s.mem.read q) at eq
      exact (Option.some.inj eq |> Prod.mk.inj).2)

end Crypto.BlsFp6MulVStandard.X86_64
