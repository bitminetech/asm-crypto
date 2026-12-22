import Proofs.P256Sign.ARMStoreR
import Proofs.P256Sign.ARMStageReplay
import Proofs.P256Sign.ARMExitTrace

namespace Crypto.P256.Sign.ARM64
open Arm64
open Crypto.ARM64.Imported (runDecoded)
open Crypto.P256.PointLoad.ARM64 (limbs)
open Crypto.P256.ModAdd.ARM64 (readLimbs WriteBlock)
open Crypto.P256.PublicKey (order)
open Crypto.HMACSHA256.ARM64 (decodedEvents decodedEvents_append)
open Crypto.AES128CTR.ARM64 (PublicRegisters)
open ECDH.ARM64 (run_append Reads)

set_option maxRecDepth 26000
set_option maxHeartbeats 3500000
attribute [local irreducible] runDecoded decodedEvents

def residueHead := (fetchWords 712 ++ reduction) ++ qualify true
def residueCode := residueHead ++ storeR

theorem residue_bytes (os) : span os 227 18 = residueHead := by cases os <;> decide +kernel

structure ResidueInput (s : State) (b : Bool) : Prop where
  order : Ready s
  x : Reads s.mem (s.sp + 712#64)
  ptr : s.readReg64 .x19 = s.sp + 776#64
  write : WriteBlock s.mem (s.sp + 776#64)
  flag : s.readReg64 .x22 = bit64 b

def xWords (s : State) := readLimbs s.mem (s.sp + 712#64)

structure Reduced (s t : State) (b : Bool) : Prop where
  words : limbs t = reduceOrder (xWords s)
  flag : t.readReg64 .x22 = bit64 (b && nonzero (reduceOrder (xWords s)))
  pc : t.pc = s.pc + 72#64
  memory : t.mem = s.mem
  live : t.status = .Running
  stack : t.sp = s.sp
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 20#5 → i ≠ 22#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem Kept.ready {n s t} (h : Kept n s t) (r : Ready s) : Ready t := by
  have eq : loadAt t = loadAt s := h.saved 26 (by decide) (by decide)
  exact ⟨h.live.trans r.live,by rw [h.memory,eq];exact r.readable,by rw [h.memory,eq];exact r.table⟩

theorem residue_head {s b} (h : ResidueInput s b) : Reduced s (runDecoded residueHead s) b := by
  let u := runDecoded (fetchWords 712) s
  let v := runDecoded reduction u
  have a : limbs u = xWords s ∧ Kept 12 s u := fetch_effect s 712 h.x
  have c : limbs v = reduceOrder (limbs u) ∧ Kept 40 u v := reduction_effect u (a.2.ready h.order)
  have f : v.readReg64 .x22 = bit64 b := (c.2.saved 22 (by decide) (by decide)).trans
    ((a.2.saved 22 (by decide) (by decide)).trans h.flag)
  have q := qualify_effect true v b f
  rw [residueHead,run_append,run_append]
  change Reduced s (runDecoded (qualify true) v) b
  refine ⟨?_,?_,?_,q.memory.trans (c.2.memory.trans a.2.memory),
    q.live.trans (c.2.live.trans (a.2.live.trans h.order.live)),
    q.stack.trans (c.2.stack.trans a.2.stack),?_⟩
  · rw [q.words,c.1,a.1]
  · rw [q.flag,c.1,a.1]
  · rw [q.pc,c.2.pc,a.2.pc,BitVec.add_assoc,BitVec.add_assoc];rfl
  · intro i lo hi n m
    exact (q.saved i lo hi n m).trans ((c.2.saved i lo hi).trans (a.2.saved i lo hi))

structure ResidueResult (s t : State) (b : Bool) : Prop where
  slot : Stored s.mem t.mem (s.sp + 776#64) ((xWords s).value % order)
  flag : t.readReg64 .x22 = bit64 (b && nonzero (reduceOrder (xWords s)))
  pc : t.pc = s.pc + 80#64
  live : t.status = .Running
  stack : t.sp = s.sp
  saved : ∀ i : BitVec 5, 18#5 ≤ i → i < 31#5 → i ≠ 20#5 → i ≠ 22#5 →
    t.readReg64 (.gpr i) = s.readReg64 (.gpr i)

theorem Reduced.ptr {s t b} (h : ResidueInput s b) (a : Reduced s t b) :
    t.readReg64 .x19 = t.sp + 776#64 := by
  rw [a.stack,← h.ptr]
  exact a.saved 19 (by decide) (by decide) (by decide) (by decide)

theorem residue_effect {s b} (h : ResidueInput s b) :
    ResidueResult s (runDecoded residueCode s) b := by
  let u := runDecoded residueHead s
  have a : Reduced s u b := residue_head h
  obtain ⟨mem,pc,live,stack,regs⟩ := store_r_effect u (a.ptr h) (by rw [a.memory,a.stack];exact h.write)
  rw [residueCode,run_append]
  change ResidueResult s (runDecoded storeR u) b
  rw [a.memory,a.stack,a.words] at mem
  refine ⟨?_,?_,?_,live.trans a.live,stack.trans a.stack,?_⟩
  · rw [show Sign.order = PublicKey.order from rfl, ← reduceOrder_value]
    exact store_limbs mem
  · rw [← a.flag]
    change (runDecoded storeR u).regs.regs 22#5 = u.regs.regs 22#5
    rw [regs]
  · rw [pc,a.pc,BitVec.add_assoc];rfl
  · intro i lo hi n m
    rw [← a.saved i lo hi n m]
    simp only [State.readReg64,regs]

end Crypto.P256.Sign.ARM64
