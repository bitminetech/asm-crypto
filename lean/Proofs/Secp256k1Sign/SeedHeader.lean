import Proofs.Secp256k1Sign.MacSeed

namespace Crypto.Secp256k1.Sign
open Arm64 (Memory)
open Crypto.HMACSHA256.ARM64 (writeWords writeWords_word writeWords_byte writeWords_outside read64_eq_of_cells)
open Crypto.ARM64.Imported (read8_write8 cells_write8_outside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 16000

def keyHeader : Nat → BitVec 64
  | 0 => 56
  | 1 => 24
  | _ => 32

def msgHeader : Nat → BitVec 64
  | 0 => 128
  | _ => 24

def repeatWord (one : Bool) (_ : Nat) : BitVec 64 :=
  if one then 0x0101010101010101 else 0

def seedHeader (m : Memory) (sp : BitVec 64) (fixed : Bool) : Memory :=
  let a := writeWords m sp keyHeader 3
  let b := writeWords a (sp + 24#64) (repeatWord false) 4
  let c := writeWords b (sp + 64#64) msgHeader 2
  let d := writeWords c (sp + 88#64) (repeatWord true) 4
  if fixed then d.write8 (sp + 120#64) 0 else d

theorem repeat_bytes (m : Memory) (p : BitVec 64) (one : Bool) :
    BytesAt (writeWords m p (repeatWord one) 4) p (if one then v0 else k0) := by
  intro i
  have hi : i.val < 32 := by cases one <;> exact i.isLt
  let j : Fin 8 := ⟨i.val % 8, by omega⟩
  have h := writeWords_byte m p (repeatWord one) 4 (i.val / 8) j (by omega) (by decide)
  rw [BitVec.add_assoc,← BitVec.ofNat_add,show 8 * (i.val / 8) + j.val = i.val by dsimp [j];omega] at h
  have val : ∀ n : Fin 8, (repeatWord one (i.val / 8)).extractLsb' (8 * n.val) 8 =
      (if one then 1#8 else 0#8) := by
    change ∀ n : Fin 8, (repeatWord one 0).extractLsb' (8 * n.val) 8 = _
    cases one <;> decide +kernel
  rw [h,val j,getElem!_pos _ i.val i.isLt]
  cases one <;> simp [k0,v0]

theorem seed_header_outside (m : Memory) (sp : BitVec 64) (fixed : Bool) (q : BitVec 64)
    (h : 121 ≤ (q - sp).toNat) : (seedHeader m sp fixed).cells q = m.cells q := by
  unfold seedHeader
  split
  all_goals try rw [cells_write8_outside _ _ _ _ (by bv_omega)]
  all_goals
    repeat rw [writeWords_outside _ _ _ _ _ (by bv_omega)]

theorem seed_header_zero (m : Memory) (sp : BitVec 64) :
    (seedHeader m sp true).read8 (sp + 120#64) = 0#8 := by simp [seedHeader,read8_write8]

theorem seed_header_perm (m : Memory) (sp : BitVec 64) (fixed : Bool) :
    (seedHeader m sp fixed).perm = m.perm := by
  funext q
  cases fixed <;> simp [seedHeader]

theorem seed_header_state {m : Memory} {sp : BitVec 64} {tail : ByteArray}
    (fixed : Bool) (size : tail.size = 64) (bytes : BytesAt m (sp + 121#64) tail) :
    MacState (seedHeader m sp fixed) sp k0 v0 tail := by
  let a := writeWords m sp keyHeader 3
  let b := writeWords a (sp + 24#64) (repeatWord false) 4
  let c := writeWords b (sp + 64#64) msgHeader 2
  let d := writeWords c (sp + 88#64) (repeatWord true) 4
  let z := seedHeader m sp fixed
  have before (q : BitVec 64) (h : (q-sp).toNat < 120) : z.cells q = d.cells q := by
    change (if fixed then d.write8 (sp + 120#64) 0 else d).cells q = _
    split
    · exact cells_write8_outside _ _ _ _ (by bv_omega)
    · rfl
  have header (i : Nat) (hi : i < 3) : z.read64 (sp + BitVec.ofNat 64 (8*i)) = keyHeader i := by
    refine Eq.trans ?_ (writeWords_word m sp keyHeader 3 i hi (by decide))
    apply read64_eq_of_cells
    intro j
    have := j.isLt
    rw [before _ (by bv_omega)]
    unfold d c b
    repeat rw [writeWords_outside _ _ _ _ _ (by bv_omega)]
  have msg (i : Nat) (hi : i < 2) :
      z.read64 (sp + 64#64 + BitVec.ofNat 64 (8*i)) = msgHeader i := by
    refine Eq.trans ?_ (writeWords_word b (sp + 64#64) msgHeader 2 i hi (by decide))
    apply read64_eq_of_cells
    intro j
    have := j.isLt
    rw [before _ (by bv_omega)]
    exact writeWords_outside _ _ _ _ _ (by bv_omega)
  refine ⟨rfl,rfl,by omega,?_,header 1 (by decide),header 2 (by decide),?_,?_,?_,?_,?_⟩
  · simpa only [Nat.mul_zero,BitVec.add_zero,keyHeader] using header 0 (by decide)
  · apply (repeat_bytes a (sp + 24#64) false).transport
    intro i
    have hi : i.val < 32 := i.isLt
    change z.cells _ = _
    rw [before _ (by bv_omega)]
    unfold d c
    rw [writeWords_outside _ _ _ _ _ (by bv_omega),writeWords_outside _ _ _ _ _ (by bv_omega)]
  · simpa only [Nat.mul_zero,BitVec.add_zero,msgHeader] using msg 0 (by decide)
  · simpa only [BitVec.add_assoc,msgHeader] using msg 1 (by decide)
  · apply (repeat_bytes c (sp + 88#64) true).transport
    intro i
    have hi : i.val < 32 := i.isLt
    exact before _ (by bv_omega)
  · apply bytes.transport
    intro i
    have := i.isLt
    exact seed_header_outside _ _ _ _ (by bv_omega)

end Crypto.Secp256k1.Sign
