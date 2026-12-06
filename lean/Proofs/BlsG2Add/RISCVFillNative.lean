import Proofs.BlsG2Add.RISCVFillSetup

set_option autoImplicit false
set_option maxRecDepth 17500
set_option maxHeartbeats 6500000

namespace Crypto.BlsG2Add.RISCV64

open Crypto.RISCV64 (CPU Addr Reg Access)
open Crypto.Baseline (Region)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsG2Double.RISCV64 (loop loopEvents write_slice)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.AES128CTR.RISCV64 (Op runDecoded observations DataGrants run_core run_keeps_register)
open Crypto.Poly1305.RISCV64 (execute)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.P256.ModAdd.RISCV64.Linked (checkFragment)

def infinityAddr (s : CPU) := (layout s).work + 288#64

theorem infinity_slice (s : CPU) : pointRegion (infinityAddr s) = slice (stackRegion s) 1744 288 := by
  change Region.mk (s.reg 2#5-1168#64+288#64) 288 = Region.mk (s.reg 2#5-2624#64+1744#64) 288
  apply congrArg (fun addr => Region.mk addr 288)
  bv_omega

theorem infinity_valid {base : Addr} (c : Invocation base) : (pointRegion (infinityAddr c.cpu)).Valid := by
  rw [infinity_slice]
  exact slice_valid _ _ _ c.stackValid (by change 2032 ≤ 2624; decide) (by decide)

theorem infinity_inside {base : Addr} (c : Invocation base) (p : Addr) (hit : (pointRegion (infinityAddr c.cpu)).Contains p) :
    (stackRegion c.cpu).Contains p := by
  rw [infinity_slice] at hit
  exact slice_inside _ _ _ c.stackValid (by change 2032 ≤ 2624; decide) (by decide) p hit

theorem keeps_reg (s : CPU) (ops : List Op) (r : Reg)
    (check : ops.all (fun op => op.registerTarget != some r) = true) :
    (runDecoded ops s).reg r = s.reg r := by
  apply run_keeps_register
  exact fun op hit => bne_iff_ne.mp (List.all_eq_true.mp check op hit)

theorem execute_keeps_reg (s : CPU) (ops : List Crypto.Poly1305.RISCV64.Op) (r : Reg)
    (check : (aesOps ops).all (fun op => op.registerTarget != some r) = true) :
    (execute ops s).reg r = s.reg r := by
  rw [← run_core]
  exact keeps_reg _ _ _ check

theorem loop_keeps_reg (s : CPU) (ops : List Crypto.Poly1305.RISCV64.Op) (r : Reg)
    (check : (aesOps ops).all (fun op => op.registerTarget != some r) = true) (n : Nat) :
    (loop ops n s).reg r = s.reg r := by
  induction n with
  | zero => rfl
  | succ n ih => exact (execute_keeps_reg (loop ops n s) _ _ check).trans ih

def zeroFilled (s : CPU) := loop zeroCycle 36 (initializedZero s)
def copyFilled (s : CPU) := loop oneCycle 6 (initializedOne (zeroFilled s))
def preparedSelection (s : CPU) := initializedSelection (copyFilled s)

def fillEvents (s : CPU) : List (List Access) :=
  (((observations zeroSetup s ++ loopEvents zeroCycle (initializedZero s) 36) ++
    observations (aesOps oneSetup) (zeroFilled s)) ++
    loopEvents oneCycle (initializedOne (zeroFilled s)) 6) ++ observations (aesOps selectionSetup) (copyFilled s)

structure Filled {base : Addr} (c : Invocation base) (s out : CPU) : Prop where
  ready : AtWrapper c.cpu out 596
  value : pointValue out.mem (infinityAddr c.cpu) = infinity
  outside : ∀ p, ¬(pointRegion (infinityAddr c.cpu)).Contains p → out.mem.cells p = s.mem.cells p
  infinityPointer : out.reg 24#5 = infinityAddr c.cpu
  doublePointer : out.reg 29#5 = (layout c.cpu).work
  genericPointer : out.reg 28#5 = (layout c.cpu).work+768#64
  count : out.reg 30#5 = 36#64
  doubleMask : out.reg 10#5 = s.reg 21#5
  genericMask : out.reg 11#5 = ~~~(s.reg 20#5)
  firstMask : out.reg 14#5 = s.reg 23#5
  secondMask : out.reg 15#5 = s.reg 22#5

theorem fill_native {base : Addr} (c : Invocation base) {s : CPU}
    (ready : AtWrapper c.cpu s 522)
    (one : (readWords s.mem (oneRegion c.cpu).base).value = 2^384%modulus) :
    Path c.cpu s (fillEvents s) (preparedSelection s) ∧ Filled c s (preparedSelection s) := by
  let z := initializedZero s
  let zEnd := zeroFilled s
  let a := initializedOne zEnd
  let aEnd := copyFilled s
  let out := preparedSelection s
  let dest := infinityAddr c.cpu
  have first : checkFragment riscvInstructions 522 zeroSetup = true := by decide +kernel
  have zInit : Path c.cpu s (observations zeroSetup s) z := Path.one ready.placed .wrapper first ready.pc (DataGrants.no_memory _ _ rfl)
  obtain ⟨zMem,zPC,zBase,zPtr,zCount,zMask⟩ := zero_setup s
  have zLocation : z.pc = c.cpu.pc+536#64 := by
    rw [show z.pc = _ from zPC,ready.pc,BitVec.add_assoc]
    rfl
  have sStack : s.reg 2#5 = (layout c.cpu).work := ready.stack
  have addr : z.reg 30#5 = dest := by rw [show z.reg 30#5 = _ from zPtr,sStack]; rfl
  have write (i : Nat) (al : i % 8 = 0) (hi : i+8 ≤ 288) :
      (Access.write (dest+BitVec.ofNat 64 i) .double).permitted c.cpu.mem = true := by
    have room := write_slice c.writeStack 1744 288 (by decide) (by change 2032 ≤ 2624; decide)
    rw [← infinity_slice] at room
    exact room i al hi
  have zs := zero_path (zInit.keeps_placed ready.placed) zLocation exact_local_sites.2.2.2.2.2.1 zCount
    (fun i => by rw [addr]; exact zInit.keeps_grant _ (ready.grants _ (write _ (by omega) (by have := i.isLt; omega))))
    36 (by decide)
  have zDone := zero_loop z zCount 36 (by decide)
  have zEndPC : zEnd.pc = c.cpu.pc+548#64 := by
    change (loop zeroCycle 36 z).pc = _
    rw [zDone.pc,if_pos rfl,zLocation,BitVec.add_assoc]
    rfl
  have throughZero := zInit.append zs
  have afterZero : Path c.cpu zEnd (observations (aesOps oneSetup) zEnd) a := fragment_path (throughZero.keeps_placed ready.placed) zEndPC exact_local_sites.2.2.2.2.2.2.1
    (DataGrants.no_memory _ _ rfl)
  obtain ⟨aMem,aPC,aRead,aDst,aCount⟩ := one_setup zEnd
  have aLocation : a.pc = c.cpu.pc+564#64 := by
    rw [show a.pc = _ from aPC,zEndPC,BitVec.add_assoc]
    rfl
  have pool : a.reg 14#5 = (oneRegion c.cpu).base := by
    rw [show a.reg 14#5 = _ from aRead,zEndPC,BitVec.add_assoc]
    rfl
  have dst : a.reg 15#5 = dest := by
    rw [show a.reg 15#5 = _ from aDst,show zEnd.reg 24#5 = z.reg 24#5 from zDone.base,
      show z.reg 24#5 = _ from zBase,sStack]
    rfl
  have throughInit := throughZero.append afterZero
  have keep := pool_read_kept a (by rw [dst]; exact infinity_valid c) (by rw [pool]; exact c.oneValid)
    (by rw [pool,dst]; exact fun p hit => c.stackOne p ⟨infinity_inside c p hit.2,hit.1⟩)
  have readOne (i : Fin 6) : (Access.read (a.reg 14#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted a.mem = true := by
    rw [pool]
    exact throughInit.keeps_grant _ (ready.grants _ (c.readOne (8 * i.val) (by omega)
      (by change _ ≤ 48; have := i.isLt; omega)))
  have writeFirst (i : Fin 6) : (Access.write (a.reg 15#5+BitVec.ofNat 64 (8 * i.val)) .double).permitted a.mem = true := by
    rw [dst]
    exact throughInit.keeps_grant _ (ready.grants _ (write _ (by omega) (by have := i.isLt; omega)))
  have writeSecond (i : Fin 6) : (Access.write (a.reg 15#5+BitVec.ofNat 64 (8 * i.val)+96#64) .double).permitted a.mem = true := by
    rw [dst,BitVec.add_assoc,← show BitVec.ofNat 64 96 = 96#64 from rfl,← BitVec.ofNat_add]
    exact throughInit.keeps_grant _ (ready.grants _ (write _ (by omega) (by have := i.isLt; omega)))
  have filled := copy_path (throughInit.keeps_placed ready.placed) aLocation exact_local_sites.2.2.2.2.2.2.2.1
    aCount keep readOne writeFirst writeSecond 6 (by decide)
  have aDone := copy_loop a aCount keep 6 (by decide)
  have aEndPC : aEnd.pc = c.cpu.pc+578#64 := by
    change (loop oneCycle 6 a).pc = _
    rw [aDone.pc,if_pos rfl,aLocation,BitVec.add_assoc]
    rfl
  have throughFill := throughInit.append filled
  have setup : Path c.cpu aEnd (observations (aesOps selectionSetup) aEnd) out := fragment_path (throughFill.keeps_placed ready.placed) aEndPC exact_local_sites.2.2.2.2.2.2.2.2.1
    (DataGrants.no_memory _ _ rfl)
  have full := throughFill.append setup
  obtain ⟨outMem,outPC,dMask,gMask,fMask,sMask,dPtr,gPtr,n⟩ := selection_setup aEnd
  have loc : out.pc = c.cpu.pc+596#64 := by
    rw [show out.pc = _ from outPC,aEndPC,BitVec.add_assoc]
    rfl
  have afterZ : zEnd.mem = writeWords s.mem dest (fun _ => 0) 36 := by
    change (loop zeroCycle 36 z).mem = _
    rw [zDone.memory,addr,show z.mem = s.mem from zMem]
  have actual : out.mem = pairStores (writeWords s.mem dest (fun _ => 0) 36) dest (wordAt a.mem (oneRegion c.cpu).base) 6 := by
    rw [show out.mem = aEnd.mem from outMem,show aEnd.mem = _ from aDone.memory,dst]
    have word : constantsWords a = wordAt a.mem (oneRegion c.cpu).base := by unfold constantsWords; rw [pool]
    rw [word,show a.mem = zEnd.mem from aMem,afterZ]
  have oneKept : readWords a.mem (oneRegion c.cpu).base = readWords s.mem (oneRegion c.cpu).base := by
    apply BlsFp12Conjugate.words_agree _ _ c.oneValid
    intro p hp
    rw [show a.mem = zEnd.mem from aMem,afterZ]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (infinity_valid c) p
      (fun bad => c.stackOne p ⟨infinity_inside c p bad,hp⟩))
  have kept (r : Reg)
      (h₀ : zeroSetup.all (fun op => op.registerTarget != some r) = true)
      (h₁ : (aesOps zeroCycle).all (fun op => op.registerTarget != some r) = true)
      (h₂ : (aesOps oneSetup).all (fun op => op.registerTarget != some r) = true)
      (h₃ : (aesOps oneCycle).all (fun op => op.registerTarget != some r) = true) : aEnd.reg r = s.reg r :=
    (loop_keeps_reg a _ r h₃ 6).trans ((execute_keeps_reg zEnd _ r h₂).trans
      ((loop_keeps_reg z _ r h₁ 36).trans (keeps_reg s _ r h₀)))
  have endKept (r : Reg)
      (h₀ : zeroSetup.all (fun op => op.registerTarget != some r) = true)
      (h₁ : (aesOps zeroCycle).all (fun op => op.registerTarget != some r) = true)
      (h₂ : (aesOps oneSetup).all (fun op => op.registerTarget != some r) = true)
      (h₃ : (aesOps oneCycle).all (fun op => op.registerTarget != some r) = true)
      (h₄ : (aesOps selectionSetup).all (fun op => op.registerTarget != some r) = true) : out.reg r = s.reg r :=
    (execute_keeps_reg aEnd _ r h₄).trans (kept r h₀ h₁ h₂ h₃)
  have g : aEnd.reg 20#5 = z.reg 20#5 :=
    (loop_keeps_reg a _ _ (by decide +kernel) 6).trans ((execute_keeps_reg zEnd _ _ (by decide +kernel)).trans
      (loop_keeps_reg z _ _ (by decide +kernel) 36))
  have ip : out.reg 24#5 = dest := by
    change (execute selectionSetup aEnd).reg 24#5 = _
    rw [execute_keeps_reg aEnd _ _ (by decide +kernel),
      show aEnd.reg 24#5 = a.reg 24#5 from loop_keeps_reg a _ _ (by decide +kernel) 6,
      show a.reg 24#5 = zEnd.reg 24#5 from execute_keeps_reg zEnd _ _ (by decide +kernel),
      show zEnd.reg 24#5 = z.reg 24#5 from zDone.base,show z.reg 24#5 = _ from zBase,sStack]
    rfl
  have ws := kept 2#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
  refine ⟨full,⟨adjust_pointer c ready full 596 loc
    (endKept 9#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (endKept 18#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (endKept 19#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))
    (endKept 2#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    ?_,?_,ip,dPtr.trans (ws.trans sStack),gPtr.trans (congrArg (·+768#64) (ws.trans sStack)),n,
    dMask.trans (kept 21#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    gMask.trans (g.trans zMask),
    fMask.trans (kept 23#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)),
    sMask.trans (kept 22#5 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel))⟩⟩
  · rw [actual]
    exact filled_point _ _ _ _ (infinity_valid c) ((congrArg BlsFpNeg.Words.value oneKept).trans one)
  · intro p away
    rw [actual,pairStores_outside _ _ _ (infinity_valid c) away _ (by decide)]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ (infinity_valid c) p away)

end Crypto.BlsG2Add.RISCV64
