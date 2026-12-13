import Proofs.BlsPsi.RISCVConjugateStage

namespace Crypto.BlsPsi.RISCV64

open Crypto.Baseline
open Crypto.RISCV64 (Addr CPU Reg Access)
open Crypto.AES128CTR.RISCV64 (runDecoded observations run_keeps_register)
open Crypto.P256.ModAdd.RISCV64.Linked (Replay)
open Crypto.BlsFp12Conjugate (copyWords copied_outside copiedRegion)
open Crypto.BlsFp12Conjugate.RISCV64 (runCopy source target copyLoop)
open Crypto.BlsFpNeg.ARM64 (readWords writeWords fieldRegion)
open Crypto.BlsFp2Mul (read_field_agree read_field_written)
open Crypto.BlsPsi2 (readCoordinate coefficientNeg)
open Crypto.HMACSHA256 (regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.ARM64.Imported (caller_outside_delta)
open Crypto.BlsPsi.ARM64 (copy_fields conjugate_reduced)

structure Conjugated {base : Addr} (c : Invocation base) (y : Bool) (s t : CPU) : Prop where
  pc : t.pc = base+BitVec.ofNat 64 (mulOffset y)
  sp : t.reg 2 = c.cpu.reg 2-400#64
  ctx : Context c t
  registers : CoordinateKept s t
  value : readCoordinate t.mem (temporary c.cpu).base =
    conjugate (readCoordinate s.mem (workCoordinate c.cpu y).base)
  outside : ∀ p, ¬(temporary c.cpu).Contains p → t.mem.cells p = s.mem.cells p

set_option maxRecDepth 18000 in
set_option maxHeartbeats 10000000 in
private theorem conjugated_of_effect {base : Addr} {c : Invocation base} {s mid child out : CPU} {y : Bool}
    (ready : ConjugateReady c y s) (entry : ConjugateData c y s mid child)
    (effect : NegEffect child out) (reg : CoordinateKept s out) (context : Context c out) :
    Conjugated c y s out := by
  let g := entry.coordinates
  have outputValid : (negOutput c.cpu).Valid := regionSlice_valid _ _ _ (frame_valid c)
    (by change 1888+48 ≤ 2048; decide)
  have memory : out.mem = writeWords child.mem (negOutput c.cpu).base
      (BlsFpNeg.negateWords (memoryWordsAt child)) := by
    have target : child.reg 11 = (negOutput c.cpu).base := g.target
    rw [effect.memory,target]
    rfl
  have nonTarget (p : Addr) (no : ¬(negOutput c.cpu).Contains p) :
      out.mem.cells p = child.mem.cells p := by
    rw [show out.mem = _ from memory,writeWords]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ outputValid _ no)
  have sep : (copyTemporary c.cpu).Disjoint (negOutput c.cpu) :=
    regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1888+48 ≤ 2048; decide)
  have real : readWords out.mem (copyTemporary c.cpu).base = readWords s.mem (workCoordinate c.cpu y).base :=
    (read_field_agree _ (copy_temp_valid c) (fun p h => nonTarget p (fun collide => sep p ⟨h,collide⟩))).trans entry.real
  have imag : (readWords out.mem (negOutput c.cpu).base).value =
      coefficientNeg ((readWords s.mem ((workCoordinate c.cpu y).base+48#64)).value) := by
    have answer := effect.value
    unfold BlsFpNeg.Result at answer
    rw [← BlsFpNeg.neg_mask_eq_reference _ (by simpa only [BlsFpNeg.Valid,BlsFpNeg.ofLE_words] using entry.admitted.canonical),
      BlsFpNeg.ofLE_words,BlsFpNeg.ofLE_words] at answer
    change (BlsFpNeg.negateWords (memoryWordsAt child)).value =
      coefficientNeg (memoryWordsAt child).value at answer
    rw [show out.mem = _ from memory,read_field_written,answer]
    exact congrArg (fun words : BlsFpNeg.Words => coefficientNeg words.value) entry.imaginary
  have pc : out.pc = base+BitVec.ofNat 64 (mulOffset y) :=
    effect.ret.trans (g.link.trans (by cases y <;> rfl))
  refine ⟨pc,(reg 2 (by decide)).trans ready.sp,context,reg,?_,?_⟩
  · change readCoordinate out.mem (temporary c.cpu).base = _
    rw [Crypto.BlsPsi.ARM64.coefficient_value]
    have low : (temporary c.cpu).base = (copyTemporary c.cpu).base := rfl
    have high : (temporary c.cpu).base+48#64 = (negOutput c.cpu).base := by
      change (frame c.cpu).base+1840#64+48#64 = (frame c.cpu).base+1888#64
      rw [BitVec.add_assoc]; rfl
    rw [high,low,real,imag]
    rfl
  · intro p no
    have eq : temporary c.cpu = Crypto.HMACSHA256.regionSlice (frame c.cpu) 1840 96 := rfl
    have small : copyTemporary c.cpu = Crypto.HMACSHA256.regionSlice (temporary c.cpu) 0 48 := by
      rw [eq]; simp [copyTemporary,Crypto.HMACSHA256.regionSlice,BitVec.add_zero]
    have upper : negOutput c.cpu = Crypto.HMACSHA256.regionSlice (temporary c.cpu) 48 48 := by
      rw [eq]; simp only [negOutput,Crypto.HMACSHA256.regionSlice,BitVec.add_assoc]
      rfl
    have valid : (temporary c.cpu).Valid := (mul_windows c y).right
    exact (nonTarget p (fun h => no (regionSlice_inside _ _ _ valid (by change 48+48 ≤ 96; decide) p (upper ▸ h)))).trans
      (entry.outside p (fun h => no (regionSlice_inside _ _ _ valid (by change 0+48 ≤ 96; decide) p (small ▸ h))))

theorem conjugation_result {base : Addr} {c : Invocation base} {s : CPU} {y : Bool} {events}
    (ready : ConjugateReady c y s) (entry : ConjugateEntry c y s)
    (path : Replay BlsFpNeg.StandardImage.riscvInstructions (Child.negX.base base) (negChild y s) events (negated (negChild y s))) :
    Conjugated c y s (negated (negChild y s)) := by
  have reg : CoordinateKept s (negated (negChild y s)) := fun r h =>
    (neg_body_keeps entry.admitted r h).trans (entry.registers r h)
  exact conjugated_of_effect ready entry (neg_effect entry.admitted) reg (entry.ctx.advance path)

end Crypto.BlsPsi.RISCV64
