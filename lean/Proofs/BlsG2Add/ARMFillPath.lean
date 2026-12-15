import Proofs.BlsG2Add.ARMFill
import Proofs.BlsG2Add.ARMRunSite

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (Replay fragment_replay checkStraightLine_permitted run_append)
open Crypto.AES128CTR.ARM64 (RegisterFrame decoded_register_frame)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords nthWord)
open Crypto.BlsFp2Add.ARM64 (words_from_read)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_outside)

theorem infinity_slice (s : State) : pointRegion (infinityBase (layout s)) = slice (stackRegion s) 1728 288 := by
  change Region.mk (s.sp-1152#64+288#64) 288 = Region.mk (s.sp-2592#64+1728#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

theorem infinity_valid {base : Word} (c : Invocation base) :
    (pointRegion (infinityBase (layout c.cpu))).Valid := by
  rw [infinity_slice]
  exact slice_valid _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide)

theorem infinity_inside {base : Word} (c : Invocation base) (p : Word)
    (hit : (pointRegion (infinityBase (layout c.cpu))).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [infinity_slice] at hit
  exact slice_inside _ _ _ c.stackValid (by change _ ≤ 2592; decide) (by decide) p hit

private theorem from_fill (m : Arm64.Memory) (dst one : Word)
    (value : (readWords m one).value = 2^384%modulus) :
    pointValue (writeWords m dst (fillWords m one) 36) dst = infinity := by
  let out := writeWords m dst (fillWords m one) 36
  have word (i j : Fin 6) :
      out.read64 (dst+BitVec.ofNat 64 (48 * i.val)+BitVec.ofNat 64 (8*j.val)) =
        if i.val = 0 ∨ i.val = 2 then wordAt m one j.val else 0#64 := by
    have k : 6 * i.val+j.val < 36 := by have := i.isLt; have := j.isLt; omega
    rw [BitVec.add_assoc,← BitVec.ofNat_add,show 48 * i.val+8*j.val = 8*(6 * i.val+j.val) by omega]
    rw [writeWords_word m dst (fillWords m one) 36 _ k (by decide)]
    unfold fillWords
    have small := j.isLt
    by_cases x : i.val = 0
    · simp [x,small]
    · by_cases y : i.val = 2
      · rw [if_neg (by omega),if_pos (by omega),if_pos (.inr y)]
        congr 1
        omega
      · rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  have readLane (j : Fin 6) :
      nthWord (readWords m one) j.val = wordAt m one j.val := by
    fin_cases j <;> simp [nthWord,readWords,wordAt]
  have zeroLane (j : Fin 6) : nthWord (⟨0,0,0,0,0,0⟩ : Words) j.val = 0#64 := by
    fin_cases j <;> rfl
  have field (i : Fin 6) :
      readWords out (dst+BitVec.ofNat 64 (48 * i.val)) =
        if i.val = 0 ∨ i.val = 2 then readWords m one else ⟨0,0,0,0,0,0⟩ := by
    by_cases h : i.val = 0 ∨ i.val = 2
    · rw [if_pos h]
      apply words_from_read
      intro j
      rw [word i j,if_pos h,readLane]
    · rw [if_neg h]
      apply words_from_read
      intro j
      rw [word i j,if_neg h,zeroLane]
  have h0 : readWords out dst = readWords m one := by
    have h := field 0
    change readWords out (dst+0#64) = readWords m one at h
    simpa only [BitVec.add_zero] using h
  have h1 : readWords out (dst+48#64) = ⟨0,0,0,0,0,0⟩ := field 1
  have h2 : readWords out (dst+96#64) = readWords m one := field 2
  have h3 : readWords out (dst+144#64) = ⟨0,0,0,0,0,0⟩ := field 3
  have h4 : readWords out (dst+192#64) = ⟨0,0,0,0,0,0⟩ := field 4
  have h5 : readWords out (dst+240#64) = ⟨0,0,0,0,0,0⟩ := field 5
  change pointValue out dst = _
  unfold pointValue readFp2 Crypto.BlsFp2Add.Coefficients.values infinity
  rw [show dst+96#64+48#64 = dst+144#64 by bv_omega,show dst+192#64+48#64 = dst+240#64 by bv_omega]
  rw [h0,h1,h2,h3,h4,h5,value]
  rfl

def atSelect (s : State) : State := runDecoded selectArgs s

structure Filled {base : Word} (c : Invocation base) (s out : State) : Prop where
  ready : AtWrapper base c.cpu out 1148
  memory : out.mem = writeWords s.mem (infinityBase (layout c.cpu)) (fillWords s.mem (oneRegion base).base) 36
  outside : ∀ p, ¬(pointRegion (infinityBase (layout c.cpu))).Contains p → out.mem.cells p = s.mem.cells p
  value : pointValue out.mem (infinityBase (layout c.cpu)) = infinity
  infinityPointer : out.readReg64 .x26 = infinityBase (layout c.cpu)
  genericPointer : out.readReg64 .x27 = genericBase (layout c.cpu)
  index : out.readReg64 .x13 = 0#64
  firstMask : out.readReg64 .x24 = s.readReg64 .x24
  secondMask : out.readReg64 .x25 = s.readReg64 .x25
  projectedX : out.readReg64 .x22 = ~~~(s.readReg64 .x22)
  projectedY : out.readReg64 .x23 = s.readReg64 .x23

theorem fill_path {base : Word} (c : Invocation base) {s : State}
    (ready : AtWrapper base c.cpu s 1004)
    (one : (readWords s.mem (oneRegion base).base).value = 2^384%modulus) :
    ∃ events, Replay (Image.wrapper.program base) s selectArgs events (atSelect s) ∧
      LinkedExecution base s events (atSelect s) ∧ Filled c s (atSelect s) := by
  let t := atSelect s
  let dest := infinityBase (layout c.cpu)
  have start : s.sp+288#64 = dest := by rw [ready.pointers.work]; rfl
  have rights : FillRights base s := by
    refine ⟨ready.pc,?_,c.oneValid,?_,?_,?_⟩
    · rw [start]; exact infinity_valid c
    · rw [start]
      exact fun p h => c.stackOne p ⟨infinity_inside c p h.1,h.2⟩
    · intro i
      apply ready.context.readable
      exact caller_region_read _ _ c.oneValid c.readOne _ _ (by change _ ≤ 48; have := i.isLt; omega)
    · intro i
      rw [start]
      apply ready.context.writable
      exact caller_region_write _ _ (infinity_valid c)
        (fun p h => c.writeStack p (infinity_inside c p h)) _ _ (by change _ ≤ 288; have := i.isLt; omega)
  have facts : FillEffect base s t := fill_effect rights
  have mem : t.mem = writeWords s.mem dest (fillWords s.mem (oneRegion base).base) 36 := by
    rw [facts.value,start]
  have exterior (p : Word) (away : ¬(pointRegion dest).Contains p) : t.mem.cells p = s.mem.cells p := by
    rw [mem]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (infinity_valid c) p away)
  have live := facts.live.trans ready.live
  have checked := selector_replay_sites.2.2.1
  obtain ⟨events,walk⟩ := fragment_replay checked ready.pc (ready.code .wrapper) live
  have path := replay_linked (routine := .wrapper) walk (checkStraightLine_permitted checked)
  have loc : t.pc = base+1148#64 := by rw [facts.pc,ready.pc,BitVec.add_assoc]; rfl
  let head := runDecoded initFill s
  let middle := runDecoded (fillOne 1012 0 ++ zeroPairs 48 3 ++ fillOne 1064 96 ++ zeroPairs 144 9) head
  have run : t = runDecoded endFill middle := by
    unfold t atSelect middle head
    rw [split_fill]
    simp only [run_append]
  have last := final_fill_effect middle
  have stackMiddle : middle.sp = s.sp := by
    have full := facts.stack
    rw [run,last.2.2.1] at full
    exact full
  have retained := decoded_register_frame (fun r => (19 ≤ r && r ≤ 21) || r == 23 || r == 24 || r == 25)
    selectArgs s (by decide +kernel)
  have keptIntermediate := decoded_register_frame (fun r => r == 22 || r == 26)
    (fillOne 1012 0 ++ zeroPairs 48 3 ++ fillOne 1064 96 ++ zeroPairs 144 9 ++ endFill) head (by decide +kernel)
  have finalMid : runDecoded
      (fillOne 1012 0 ++ zeroPairs 48 3 ++ fillOne 1064 96 ++ zeroPairs 144 9 ++ endFill) head = t := by
    simp only [run_append,run,middle]
  rw [finalMid] at keptIntermediate
  have ctx := ready.context.advance c path (by
    intro p h
    apply exterior p
    intro collides
    have inStack := infinity_inside c p collides
    rcases h with pool | squared | ⟨op, table⟩
    · exact c.stackPool p ⟨inStack,pool⟩
    · exact c.stackSquared p ⟨inStack,squared⟩
    · exact c.stackSquarePool op p ⟨inStack,table⟩)
  refine ⟨events,walk,path,⟨⟨⟨?_,?_,?_,facts.stack.trans ready.pointers.work⟩,loc,live,
    LinkedExecution.keeps_code path ready.code,ctx⟩,mem,exterior,?_,?_,?_,?_,?_,?_,?_,?_⟩⟩
  · exact (retained.regs 19#5 (by decide)).trans ready.pointers.first
  · exact (retained.regs 20#5 (by decide)).trans ready.pointers.second
  · exact (retained.regs 21#5 (by decide)).trans ready.pointers.dst
  · rw [mem]
    exact from_fill _ _ _ one
  · exact (keptIntermediate.regs 26#5 (by decide)).trans ((initial_fill_effect s).2.2.2.2.1.trans start)
  · change t.readReg64 .x27 = _
    rw [run,last.2.2.2.2.1,stackMiddle,ready.pointers.work]
    rfl
  · change t.readReg64 .x13 = _
    rw [run]
    exact last.2.2.2.2.2
  · exact retained.regs 24#5 (by decide)
  · exact retained.regs 25#5 (by decide)
  · exact (keptIntermediate.regs 22#5 (by decide)).trans (initial_fill_effect s).2.2.2.2.2
  · exact retained.regs 23#5 (by decide)

end Crypto.BlsG2Add.ARM64
