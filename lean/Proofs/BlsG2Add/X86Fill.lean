import Proofs.BlsG2Add.X86FillBlocks

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 7500000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside read64_eq_of_cells)
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.Poly1305.X86_64 (execute_append)
open Crypto.BlsFp2Neg.X86_64 (lea_reg)

def inversion : Instr := ⟨.un .not .q (.reg .r14),3⟩
def fillHead : List Instr := [inversion,leaQ .r13 (fromReg .rsp 288) 8]
def fillClear : List Instr := [zeroReg .rcx]

def afterHead (s : Cpu) := execute fillHead s
def afterFirst (s : Cpu) := execute (fillOne 1485 0) (afterHead s)
def afterZeros (s : Cpu) := execute (zeroWords 48 4 6) (afterFirst s)
def afterSecond (s : Cpu) := execute (fillOne 1590 96) (afterZeros s)
def afterFinal (s : Cpu) := execute (zeroWords 144 7 18) (afterSecond s)
def preparedSelection (s : Cpu) := execute fillClear (afterFinal s)

theorem fill_split : fillCode = ((((fillHead ++ fillOne 1485 0) ++ zeroWords 48 4 6) ++ fillOne 1590 96) ++
    zeroWords 144 7 18) ++ fillClear := by decide +kernel

theorem exact_fill (s : Cpu) : execute fillCode s = preparedSelection s := by
  rw [fill_split]
  simp only [execute_append]
  rfl

theorem head_effect (s : Cpu) (live : s.ms = none) :
    afterHead s = {s with
      regs := (s.regs.set .r14 (~~~s.regs.get .r14)).set .r13 (s.regs.get .rsp+288#64),
      rip := s.rip+11#64} := by
  have invert : step inversion s = {s with regs := s.regs.set .r14 (~~~s.regs.get .r14),rip := s.rip+3#64} := by
    simp [inversion,step,Cpu.stopped,live,Op.lockIllegal,Operand.locked,Cpu.readOperand,Cpu.writeOperand,
      Cpu.getReg,Cpu.setReg,Cpu.setRip,Value.trunc_q,Value.writeView_q]
  change step (leaQ .r13 (fromReg .rsp 288) 8) (step inversion s) = _
  rw [show step (leaQ .r13 (fromReg .rsp 288) 8) (step inversion s) = _ from
    lea_reg _ _ _ _ _ (by rw [invert]; exact live),invert]
  simp [Regs.get_set_ne,BitVec.add_assoc]

theorem index_clear (s : Cpu) (live : s.ms = none) :
    execute fillClear s =
      {s with
        regs := s.regs.set .rcx 0,
        flags := Flags.logic .d 0 (s.oracle.bits s.oracle.cursor) s.flags,
        oracle := {s.oracle with cursor := s.oracle.cursor+1},rip := s.rip+2#64} := by
  change step (zeroReg .rcx) s = _
  rw [zeroReg,step_xor_reg_reg .d .rcx .rcx (by exact live)]
  simp [Value.writeView,Value.trunc]

def infinityAddress (s : Cpu) : Val := (layout s).work+288#64

theorem infinity_slice (s : Cpu) : pointRegion (infinityAddress s) = slice (stackRegion s) 1152 288 := by
  change Region.mk (s.regs.get .rsp-1112#64+288#64) 288 = Region.mk (s.regs.get .rsp-1976#64+1152#64) 288
  apply congrArg (fun address => Region.mk address 288)
  bv_omega

theorem infinity_valid {base : Val} (c : Invocation base) : (pointRegion (infinityAddress c.cpu)).Valid := by
  rw [infinity_slice]
  exact slice_valid _ _ _ c.stackValid (by change 1152 + 288 ≤ 1976; decide) (by decide)

theorem infinity_inside {base : Val} (c : Invocation base) (p : Val)
    (hit : (pointRegion (infinityAddress c.cpu)).Contains p) : (stackRegion c.cpu).Contains p := by
  rw [infinity_slice] at hit
  exact slice_inside _ _ _ c.stackValid (by change 1152 + 288 ≤ 1976; decide) (by decide) p hit

structure FillPhases {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  headPC : (afterHead s).rip = base+1485#64
  headLive : (afterHead s).ms = none
  first : FillBlock (afterHead s) (afterFirst s) 0 (wordAt (byteView (afterHead s).mem) (oneRegion base).base) 6 57
  zero : FillBlock (afterFirst s) (afterZeros s) 48 (fun _ => 0) 6 48
  second : FillBlock (afterZeros s) (afterSecond s) 96 (wordAt (byteView (afterZeros s).mem) (oneRegion base).base) 6 57
  finish : FillBlock (afterSecond s) (afterFinal s) 144 (fun _ => 0) 18 135
  infHead : (afterHead s).regs.get .r13 = infinityAddress c.cpu
  infFirst : (afterFirst s).regs.get .r13 = infinityAddress c.cpu
  infZeros : (afterZeros s).regs.get .r13 = infinityAddress c.cpu
  infSecond : (afterSecond s).regs.get .r13 = infinityAddress c.cpu

structure FillFacts {base : Val} (c : Invocation base) (s : Cpu) : Prop where
  phases : FillPhases c s
  memory : byteView (preparedSelection s).mem =
    writeWords (byteView s.mem) (infinityAddress c.cpu) (infinityWords (byteView s.mem) (oneRegion base).base) 36
  held (r : GPR) : r ≠ .rax → r ≠ .rcx → r ≠ .rdx → r ≠ .r13 → r ≠ .r14 →
    (preparedSelection s).regs.get r = s.regs.get r
  infinity : (preparedSelection s).regs.get .r13 = infinityAddress c.cpu
  inverted : (preparedSelection s).regs.get .r14 = ~~~(s.regs.get .r14)
  index : (preparedSelection s).regs.get .rcx = 0#64
  pc : (preparedSelection s).rip = base+1784#64
  live : (preparedSelection s).ms = none

theorem fill_facts {base : Val} (c : Invocation base) {s : Cpu} (ready : AtWrapper c s 1474) :
    FillFacts c s := by
  let dest := infinityAddress c.cpu
  let one := (oneRegion base).base
  let a := afterHead s
  let b := afterFirst s
  let d := afterZeros s
  let e := afterSecond s
  let f := afterFinal s
  let out := preparedSelection s
  have head := head_effect s ready.ready.live
  have hpc : a.rip = base+1485#64 := by
    rw [show a = _ from head,ready.ready.pc,BitVec.add_assoc]
    rfl
  have hlive : a.ms = none := by rw [show a = _ from head]; exact ready.ready.live
  have hmem : a.mem = s.mem := by rw [show a = _ from head]
  have hptr : a.regs.get .r13 = dest := by rw [show a = _ from head,Regs.get_set_same,ready.ready.pointers.workspace]; rfl
  have lane (off : Nat) (fit : off+48 ≤ 288) : laneRegion (dest+BitVec.ofNat 64 off) =
      slice (pointRegion dest) off 48 := rfl
  have bounds (off : Nat) (fit : off+48 ≤ 288) : (laneRegion (dest+BitVec.ofNat 64 off)).Valid :=
    lane off fit ▸ slice_valid _ off 48 (infinity_valid c) fit (by decide)
  have disjoint (off : Nat) (fit : off+48 ≤ 288) :
      (laneRegion (dest+BitVec.ofNat 64 off)).Disjoint (laneRegion one) := by
    rw [lane off fit]
    exact fun p hit => c.stackOne p ⟨infinity_inside c p (slice_inside _ _ _ (infinity_valid c) fit (by decide) p hit.1),hit.2⟩
  have v0 : (laneRegion (a.regs.get .r13+0#64)).Valid := by rw [hptr]; exact bounds 0 (by decide)
  have d0 : (laneRegion (a.regs.get .r13+0#64)).Disjoint (laneRegion one) := by rw [hptr]; exact disjoint 0 (by decide)
  have copyA := fill_copy (pc := 1485) 0 hlive hpc c.oneValid v0 d0
  have bp : b.regs.get .r13 = dest := (copyA.held .r13 (by decide) (by decide) (by decide)).trans hptr
  have zeroA := fill_zero b 48 4 6 copyA.live
  have dp : d.regs.get .r13 = dest := (zeroA.held .r13 (by decide) (by decide) (by decide)).trans bp
  have dpc : d.rip = base+1590#64 := by
    rw [show d.rip = _ from zeroA.pc,show b.rip = _ from copyA.pc,hpc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have v2 : (laneRegion (d.regs.get .r13+96#64)).Valid := by rw [dp]; exact bounds 96 (by decide)
  have d2 : (laneRegion (d.regs.get .r13+96#64)).Disjoint (laneRegion one) := by rw [dp]; exact disjoint 96 (by decide)
  have copyB := fill_copy (pc := 1590) 96 zeroA.live dpc c.oneValid v2 d2
  have ep : e.regs.get .r13 = dest := (copyB.held .r13 (by decide) (by decide) (by decide)).trans dp
  have zeroB := fill_zero e 144 7 18 copyB.live
  have cleared := index_clear f zeroB.live
  have keep (r : GPR) (nc : r ≠ .rcx) (nd : r ≠ .rdx) (na : r ≠ .rax) :
      out.regs.get r = a.regs.get r := by
    rw [show out = _ from cleared,Regs.get_set_ne _ _ _ _ (Ne.symm nc)]
    exact (zeroB.held r nc nd na).trans
      ((copyB.held r nc nd na).trans ((zeroA.held r nc nd na).trans (copyA.held r nc nd na)))
  refine ⟨⟨hpc,hlive,copyA,zeroA,copyB,zeroB,hptr,bp,dp,ep⟩,?_,?_,
    (keep .r13 (by decide) (by decide) (by decide)).trans hptr,?_,?_,?_,?_⟩
  · have first : byteView b.mem = writeWords (byteView s.mem) dest (wordAt (byteView s.mem) one) 6 := by
      rw [show byteView b.mem = _ from copyA.memory,hptr,hmem,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
    have initial : byteView d.mem =
        writeWords (byteView s.mem) dest (fun i => if i < 6 then wordAt (byteView s.mem) one i else 0#64) 12 := by
      rw [show byteView d.mem = _ from zeroA.memory,bp,first]
      exact write_words_join _ _ 6 6 _ _
    have sameOne : ∀ i < 6, wordAt (byteView d.mem) one i = wordAt (byteView s.mem) one i := by
      intro i bound
      unfold wordAt
      apply read64_eq_of_cells
      intro j
      rw [initial]
      have loc := caller_region_contains_offset (oneRegion base) c.oneValid (8 * i+j.val)
        (by change _ < 48; have := j.isLt; omega)
      have apart : ¬(pointRegion dest).Contains (one+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 j.val) := by
        intro clash
        exact c.stackOne _ ⟨infinity_inside c _ clash,by
          simpa only [one,BitVec.ofNat_add,BitVec.add_assoc] using loc⟩
      exact writeWords_outside _ _ _ _ _ (by
        have h : 288 ≤ ((one+BitVec.ofNat 64 (8 * i)+BitVec.ofNat 64 j.val) - dest).toNat :=
          caller_outside_delta _ (infinity_valid c) _ apart
        exact Nat.le_trans (by decide : 8*12 ≤ 288) h)
    have next : byteView e.mem =
        writeWords (byteView s.mem) dest (fun i =>
          if i < 12 then (if i < 6 then wordAt (byteView s.mem) one i else 0#64)
          else wordAt (byteView s.mem) one (i-12)) 18 := by
      have memory : byteView e.mem = writeWords (byteView d.mem) (d.regs.get .r13+96#64)
          (wordAt (byteView d.mem) (oneRegion base).base) 6 := copyB.memory
      rw [memory,dp]
      rw [write_words_replace _ _ 6 _ _ sameOne,initial]
      exact write_words_join _ _ 12 6 _ _
    change byteView out.mem = _
    have memory : byteView f.mem = writeWords (byteView e.mem) (e.regs.get .r13+144#64) (fun _ => 0#64) 18 := zeroB.memory
    rw [show out = _ from cleared,memory,ep,next,
      show 144#64 = BitVec.ofNat 64 (8 * 18) from rfl,write_words_join _ _ 18 18]
    apply write_words_replace
    intro i fit
    unfold infinityWords
    by_cases first : i < 6
    · simp [one,first,show i < 12 by omega,show i < 18 by omega]
    · by_cases gap : i < 12
      · simp [one,first,gap,show i < 18 by omega,show ¬12 ≤ i by omega]
      · by_cases second : i < 18
        · simp [one,first,gap,second,show 12 ≤ i by omega]
        · simp [one,first,second]
  · intro r na nc nd n13 n14
    rw [keep r nc nd na,show a = _ from head,Regs.get_set_ne _ _ _ _ (Ne.symm n13),Regs.get_set_ne _ _ _ _ (Ne.symm n14)]
  · rw [keep .r14 (by decide) (by decide) (by decide),show a = _ from head,
      Regs.get_set_ne _ _ _ _ (show GPR.r13 ≠ .r14 by decide),Regs.get_set_same]
  · change out.regs.get .rcx = _
    rw [show out = _ from cleared,Regs.get_set_same]
    rfl
  · change out.rip = _
    rw [show out = _ from cleared,show f.rip = _ from zeroB.pc,show e.rip = d.rip+57#64 from copyB.pc,dpc]
    simp only [BitVec.add_assoc]
    rfl
  · change out.ms = _
    rw [show out = _ from cleared]
    exact zeroB.live

end Crypto.BlsG2Add.X86_64
