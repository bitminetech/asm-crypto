import Proofs.BlsG2Add.ARMFillOne
import Proofs.BlsG2Add.ARMFillZero
import Proofs.BlsG2Add.ARMOutputLoop
import Proofs.Keccak256.WordFrame

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

namespace Crypto.BlsG2Add.ARM64

open Arm64 (State Instr)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.Poly1305.ARM64 (run_append addImm)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFpNeg (Words modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (copiedRegion copyWords slice slice_valid slice_inside prefix_subset prefix_valid)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsG1Double (later_read)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_canRead writeWords_canWrite writeWords_word
  writeWords_outside read64_eq_of_cells)

def infinityBase (l : Layout) : Word := l.work + 288#64

def initFill : List Instr :=
  [.logicalShift .W64 .ORN .x22 .xzr .x22 .LSL 0,addImm .x26 .sp 288]

def endFill : List Instr := [addImm .x27 .sp 768,.moveWide .W64 .MOVZ .x13 0 0]

theorem split_fill :
    selectArgs = initFill ++ fillOne 1012 0 ++ zeroPairs 48 3 ++ fillOne 1064 96 ++ zeroPairs 144 9 ++ endFill := by rfl

def fillWords (m : Arm64.Memory) (one : Word) (i : Nat) : Word :=
  if i < 6 then wordAt m one i else if 12 ≤ i ∧ i < 18 then wordAt m one (i-12) else 0#64

private theorem consecutive_stores (m : Arm64.Memory) (base : Word) (words : Nat → Word) (a b : Nat) :
    writeWords (writeWords m base words a) (base+BitVec.ofNat 64 (8*a)) (fun i => words (a + i)) b =
      writeWords m base words (a+b) := by
  induction b with
  | zero => rfl
  | succ n ih =>
    rw [writeWords,ih,show a+(n+1) = (a+n)+1 by omega,writeWords]
    rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]

theorem initial_fill_effect (s : State) :
    let t := runDecoded initFill s
    t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x26 = s.sp+288#64 ∧ t.readReg64 .x22 = ~~~(s.readReg64 .x22) := by
  simp [initFill,runDecoded,addImm,Arm64.execInstWithSvc,Arm64.execLogicalShift,Arm64.execAddSubImm,
    Arm64.evalLogical,Arm64.shiftVal,Arm64.shift64,Arm64.evalAddSub,State.readReg,State.readReg64,
    State.writeReg,State.writeReg64,State.advancePC,State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,
    Arm64.Reg.x22,Arm64.Reg.x26,Arm64.Reg.xzr,Arm64.Reg.sp,addWithCarry64_add,BitVec.add_assoc]

theorem final_fill_effect (s : State) :
    let t := runDecoded endFill s
    t.mem = s.mem ∧ t.pc = s.pc+8#64 ∧ t.sp = s.sp ∧ t.status = s.status ∧
      t.readReg64 .x27 = s.sp+768#64 ∧ t.readReg64 .x13 = 0#64 := by
  simp [endFill,runDecoded,addImm,Arm64.execInstWithSvc,Arm64.execMoveWide,Arm64.execAddSubImm,
    Arm64.evalAddSub,State.readReg,State.readReg64,State.writeReg,State.writeReg64,State.advancePC,
    State.setPC,Arm64.RegFile.read,Arm64.RegFile.write,Arm64.Reg.x13,Arm64.Reg.x27,
    Arm64.Reg.sp,addWithCarry64_add,BitVec.add_assoc]

structure FillRights (base : Word) (s : State) : Prop where
  wherePC : s.pc = base+1004#64
  extent : (pointRegion (s.sp+288#64)).Valid
  pool : (oneRegion base).Valid
  separate : (pointRegion (s.sp+288#64)).Disjoint (oneRegion base)
  reads : ∀ i : Fin 6, s.mem.canRead ((oneRegion base).base+BitVec.ofNat 64 (8 * i.val)) 8 = true
  writes : ∀ i : Fin 36, s.mem.canWrite (s.sp+288#64+BitVec.ofNat 64 (8 * i.val)) 8 = true

structure FillEffect (base : Word) (s t : State) : Prop where
  value : t.mem = writeWords s.mem (s.sp+288#64) (fillWords s.mem (oneRegion base).base) 36
  pc : t.pc = s.pc+144#64
  stack : t.sp = s.sp
  live : t.status = s.status

private theorem fill_write_right {base : Word} {s : State} (rights : FillRights base s) {start count : Nat}
    (fits : start+count ≤ 36) :
    ∀ i : Fin count, s.mem.canWrite (s.sp+288#64+BitVec.ofNat 64 (8*start)+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
  intro i
  rw [BitVec.add_assoc,← BitVec.ofNat_add,← Nat.mul_add]
  exact rights.writes ⟨start + i.val,by have := i.isLt; omega⟩

private theorem fill_target {base : Word} {s : State} (rights : FillRights base s) (start : Nat)
    (fits : start+6 ≤ 36) :
    (copiedRegion (s.sp+288#64+BitVec.ofNat 64 (8*start)) 6).Valid ∧
      (copiedRegion (s.sp+288#64+BitVec.ofNat 64 (8*start)) 6).Disjoint (oneRegion base) := by
  have inside : 8*start+48 ≤ 288 := by omega
  exact ⟨slice_valid _ _ _ rights.extent inside (by decide),
    fun p hit => rights.separate p ⟨slice_inside _ _ _ rights.extent inside (by decide) p hit.1,hit.2⟩⟩

private def preservesBase (r : Nat) : Bool := r == 26

private theorem keeps_fill_base (s : State) (code : List Instr)
    (frame : code.all (Crypto.AES128CTR.ARM64.preservesRegisters preservesBase) = true) :
    (runDecoded code s).readReg64 .x26 = s.readReg64 .x26 := by
  exact (Crypto.AES128CTR.ARM64.decoded_register_frame preservesBase code s frame).regs 26#5 (by decide)

private theorem append_block (m : Arm64.Memory) (dst : Word) (word part : Nat → Word) (start count : Nat)
    (same : ∀ i < count, part i = word (start + i)) :
    writeWords (writeWords m dst word start) (dst+BitVec.ofNat 64 (8*start)) part count =
      writeWords m dst word (start+count) := by
  rw [Crypto.Keccak256.writeWords_congr _ _ part (fun i => word (start + i)) count same]
  exact consecutive_stores m dst word start count

private theorem pool_retained {base : Word} {s : State} (rights : FillRights base s) (n : Nat) (fits : n ≤ 36)
    (i : Nat) (small : i < 6) :
    wordAt (writeWords s.mem (s.sp+288#64) (fillWords s.mem (oneRegion base).base) n) (oneRegion base).base i =
      wordAt s.mem (oneRegion base).base i := by
  unfold wordAt
  apply read64_eq_of_cells
  intro j
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have hit := caller_region_contains_offset _ rights.pool (8 * i+j.val) (by change _ < 48; have := j.isLt; omega)
  apply writeWords_outside
  apply caller_outside_delta _ (prefix_valid fits rights.extent)
  exact fun collision => rights.separate _ ⟨prefix_subset fits collision,hit⟩

theorem fill_effect {base : Word} {s : State} (rights : FillRights base s) :
    FillEffect base s (runDecoded selectArgs s) := by
  let a := runDecoded initFill s
  let b := runDecoded (fillOne 1012 0) a
  let c := runDecoded (zeroPairs 48 3) b
  let d := runDecoded (fillOne 1064 96) c
  let e := runDecoded (zeroPairs 144 9) d
  let one := (oneRegion base).base
  let dst := s.sp+288#64
  let words := fillWords s.mem one
  obtain ⟨aMem,aPC,aStack,aLive,aBase,_⟩ := initial_fill_effect s
  have aSite : a.pc = base+BitVec.ofNat 64 1012 := by rw [aPC,rights.wherePC,BitVec.add_assoc]; rfl
  have copyFirst : CopyReady a one (a.readReg64 .x26+(0#12).zeroExtend 64) 3 := by
    rw [aBase,show (0#12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero]
    refine ⟨rights.pool,?_,?_,
      fun i => aMem.symm ▸ rights.reads i,fun i => aMem.symm ▸ rights.writes ⟨i.val,by have := i.isLt; omega⟩⟩
    · simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero] using (fill_target rights 0 (by decide)).1
    · simpa only [show BitVec.ofNat 64 (8*0) = 0#64 from rfl,BitVec.add_zero] using (fill_target rights 0 (by decide)).2
  have x : CopyDone a b one (a.readReg64 .x26+(0#12).zeroExtend 64) 3 36 :=
    write_one a base 1012 0 aSite copyFirst
  have bMem : b.mem = writeWords s.mem dst words 6 := by
    rw [x.memory,aMem,aBase,show (0#12).zeroExtend 64 = 0#64 from rfl,BitVec.add_zero,copyWords]
    apply Crypto.Keccak256.writeWords_congr
    intro i small
    simp only [words,fillWords,if_pos small,wordAt]
  have bBase : b.readReg64 .x26 = dst := (keeps_fill_base a _ (by decide +kernel)).trans aBase
  have bGrants : ∀ i : Fin 6, b.mem.canWrite (b.readReg64 .x26+(48#12).zeroExtend 64+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [bMem,bBase,writeWords_canWrite]
    exact fill_write_right rights (start := 6) (by decide) i
  obtain ⟨cWritten,cPC,cStack,cLive⟩ := zero_output b 48 3 bGrants
  have cMem : c.mem = writeWords s.mem dst words 12 := by
    rw [cWritten,bBase,bMem]
    apply append_block
    intro i small
    unfold words fillWords
    simp only [if_neg (by omega : ¬6 + i < 6),if_neg (by omega : ¬(12 ≤ 6 + i ∧ 6 + i < 18))]
    rfl
  have cBase : c.readReg64 .x26 = dst := (keeps_fill_base b _ (by decide +kernel)).trans bBase
  have cSite : c.pc = base+BitVec.ofNat 64 1064 := by
    rw [cPC,x.pc,aSite]
    simp only [BitVec.add_assoc]
    rfl
  have copySecond : CopyReady c one (c.readReg64 .x26+(96#12).zeroExtend 64) 3 := by
    rw [cBase]
    exact ⟨rights.pool,(fill_target rights 12 (by decide)).1,(fill_target rights 12 (by decide)).2,
      fun i => cMem.symm ▸ writeWords_canRead _ _ _ _ _ _ (rights.reads i),
      fun i => by rw [cMem,writeWords_canWrite]; exact fill_write_right rights (start := 12) (by decide) i⟩
  have y : CopyDone c d one (c.readReg64 .x26+(96#12).zeroExtend 64) 3 36 :=
    write_one c base 1064 96 cSite copySecond
  have dMem : d.mem = writeWords s.mem dst words 18 := by
    rw [y.memory,cBase,cMem,copyWords]
    apply append_block
    intro i small
    change wordAt (writeWords s.mem dst words 12) one i = words (12 + i)
    rw [pool_retained rights 12 (by decide) i small]
    unfold words fillWords
    rw [if_neg (by omega : ¬12 + i < 6),if_pos (by omega : 12 ≤ 12 + i ∧ 12 + i < 18)]
    congr 1
    omega
  have dBase : d.readReg64 .x26 = dst := (keeps_fill_base c _ (by decide +kernel)).trans cBase
  have dGrants : ∀ i : Fin 18, d.mem.canWrite (d.readReg64 .x26+(144#12).zeroExtend 64+BitVec.ofNat 64 (8 * i.val)) 8 = true := by
    intro i
    rw [dMem,dBase,writeWords_canWrite]
    exact fill_write_right rights (start := 18) (by decide) i
  obtain ⟨eWritten,ePC,eStack,eLive⟩ := zero_output d 144 9 dGrants
  have eMem : e.mem = writeWords s.mem dst words 36 := by
    rw [eWritten,dBase,dMem]
    apply append_block
    intro i small
    unfold words fillWords
    simp only [if_neg (by omega : ¬18 + i < 6),if_neg (by omega : ¬(12 ≤ 18 + i ∧ 18 + i < 18))]
    rfl
  obtain ⟨fMem,fPC,fStack,fLive,_,_⟩ := final_fill_effect e
  rw [split_fill]
  simp only [run_append]
  change FillEffect base s (runDecoded endFill e)
  refine ⟨fMem.trans eMem,?_,fStack.trans (eStack.trans (y.stack.trans (cStack.trans (x.stack.trans aStack)))),
    fLive.trans (eLive.trans (y.live.trans (cLive.trans (x.live.trans aLive))))⟩
  rw [fPC,ePC,y.pc,cPC,x.pc,aPC]
  simp only [BitVec.add_assoc]
  rfl

end Crypto.BlsG2Add.ARM64
