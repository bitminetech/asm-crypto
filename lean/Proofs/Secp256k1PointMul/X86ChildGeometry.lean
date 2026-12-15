import Proofs.Secp256k1PointMul.X86Replay

namespace Crypto.Secp256k1.PointMul.X86_64

open X86
open Crypto.Baseline (Authority Region)
open Crypto.HMACSHA256 (regionSlice regionSlices_disjoint regionSlice_inside regionSlice_valid disjoint_subsets
  stackRegion)
open Crypto.X86_64 (DataByte)
open Crypto.P256.PointLoad.X86_64 (Readable Writable)

set_option maxRecDepth 10000

private theorem regs_aligned (sp : Val) (h : sp.toNat % 16 = 0) :
    (sp - 8#64).toNat % 16 = 8 := by
  rw [BitVec.toNat_sub, Nat.mod_mod_of_dvd _ (by decide : 16 ∣ 2^64), Nat.add_mod, h]
  decide

def Child.spillOffset : Child → Nat
  | .double => 160
  | .add => 0

def Child.spillBytes : Child → Nat
  | .double => 400
  | .add => 560

def Child.inputOff : Child → Nat
  | .double => 0
  | .add => 96

def firstSlot (c : Child) (s : Cpu) : Region := regionSlice (workspace s) (568 + c.inputOff) 96

def secondSlot (s : Cpu) : Region := regionSlice (workspace s) 760 96

def resultSlot (c : Child) (s : Cpu) : Region := regionSlice (workspace s) (568 + c.outOffset) 96

def spillSlot (c : Child) (s : Cpu) : Region := regionSlice (workspace s) c.spillOffset c.spillBytes

def frameSlot (c : Child) (s : Cpu) : Region := regionSlice (workspace s) c.spillOffset (c.spillBytes + 8)

def linkSlot (s : Cpu) : Region := regionSlice (workspace s) 560 8

structure ChildGeometry (c : Child) (base : Val) (a : Authority) (s t : Cpu) : Prop where
  aligned : (t.regs.get .rsp).toNat % 16 = 8
  input : Readable a (firstSlot c s)
  second : Readable a (secondSlot s)
  output : Writable a (resultSlot c s)
  stackRead : Readable a (spillSlot c s)
  stackWrite : Writable a (spillSlot c s)
  ret : Readable a (linkSlot s)
  frameValid : (frameSlot c s).Valid
  frameInput : (frameSlot c s).Disjoint (firstSlot c s)
  frameSecond : (frameSlot c s).Disjoint (secondSlot s)
  frameOutput : (frameSlot c s).Disjoint (resultSlot c s)
  frameTable : (frameSlot c s).Disjoint (tableAt base)
  outputTable : (resultSlot c s).Disjoint (tableAt base)
  returnCanonical : canonical (t.mem.readSize .q (t.regs.get .rsp)) = true

theorem Child.geometry {base : Val} {a : Authority} {s t : Cpu} (c : Child)
    (w : Work base a s) (e : ChildEntered c base s t) : ChildGeometry c base a s t := by
  have fits (c : Child) : c.spillOffset + (c.spillBytes + 8) ≤ 856 := by cases c <;> decide
  have out (c : Child) : (568 + c.outOffset) + 96 ≤ 856 := by cases c <;> decide
  have order (c : Child) : c.spillOffset + (c.spillBytes + 8) ≤ 568 := by cases c <;> decide
  refine ⟨by rw [e.stack]; exact regs_aligned _ w.aligned,
    read_slot w _ _ (by cases c <;> decide), read_slot w _ _ (by decide), write_slot w _ _ (out c),
    read_slot w _ _ (by have := fits c; omega), write_slot w _ _ (by have := fits c; omega),
    read_slot w _ _ (by decide), regionSlice_valid _ _ _ w.readable.valid (fits c),
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by have := order c; omega) (by cases c <;> change _ ≤ 856 <;> decide)
  · exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by have := order c; omega) (by change 760 + 96 ≤ 856; decide)
  · exact regionSlices_disjoint _ _ _ _ _ w.readable.valid (by have := order c; omega) (out c)
  · exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (fits c)) (fun _ h => h)
  · exact disjoint_subsets w.apart (regionSlice_inside _ _ _ w.readable.valid (out c)) (fun _ h => h)
  · rw [e.link]
    exact w.addr _ (by cases c <;> decide)

theorem firstSlot_address {c : Child} {base : Val} {s t : Cpu} (e : ChildEntered c base s t) :
    firstSlot c s = ⟨t.regs.get .rdi, 96⟩ := by
  rw [firstSlot, slot, e.first]
  have off : BitVec.ofNat 64 c.inputOff = c.inOffset := by cases c <;> rfl
  rw [BitVec.ofNat_add, ← BitVec.add_assoc, off, BitVec.sub_add_cancel]

theorem secondSlot_address {base : Val} {s t : Cpu} (e : ChildEntered .add base s t) :
    secondSlot s = ⟨t.regs.get .rsi, 96⟩ := by
  rw [secondSlot, slot, e.second rfl]
  congr 1
  bv_omega

theorem resultSlot_address {c : Child} {base : Val} {s t : Cpu} (e : ChildEntered c base s t) :
    resultSlot c s = ⟨t.regs.get c.outReg, 96⟩ := by
  rw [resultSlot, slot, e.result, BitVec.ofNat_add, ← BitVec.add_assoc]
  congr 1
  bv_omega

theorem linkSlot_address {c : Child} {base : Val} {s t : Cpu} (e : ChildEntered c base s t) :
    linkSlot s = ⟨t.regs.get .rsp, 8⟩ := by
  rw [linkSlot, slot, e.stack]
  congr 1
  bv_omega

theorem spillSlot_address {c : Child} {base : Val} {s t : Cpu} (e : ChildEntered c base s t) :
    spillSlot c s = stackRegion (t.regs.get .rsp) c.spillBytes := by
  rw [spillSlot, slot, stackRegion, e.stack]
  cases c
  · change (⟨s.regs.get .rsp - 568#64 + 160#64, 400⟩ : Region) =
      ⟨s.regs.get .rsp - 8#64 - 400#64, 400⟩
    congr 1
    bv_omega
  · change (⟨s.regs.get .rsp - 568#64 + 0#64, 560⟩ : Region) =
      ⟨s.regs.get .rsp - 8#64 - 560#64, 560⟩
    congr 1
    bv_omega

theorem frameSlot_address {c : Child} {base : Val} {s t : Cpu} (e : ChildEntered c base s t) :
    frameSlot c s = ⟨(stackRegion (t.regs.get .rsp) c.spillBytes).base, c.spillBytes + 8⟩ := by
  have h := congrArg Region.base (spillSlot_address e)
  exact congrArg (fun addr => (⟨addr, c.spillBytes + 8⟩ : Region)) h

end Crypto.Secp256k1.PointMul.X86_64
