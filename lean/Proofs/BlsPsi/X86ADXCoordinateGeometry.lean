import Proofs.BlsPsi.X86ADXAfterAffine
import Proofs.BlsPsi.X86ADXRealCopy
import Proofs.BlsPsi.X86ADXNegChild

namespace Crypto.BlsPsi.X86_64.ADX

open X86 Crypto.Baseline
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Neg (resultAddr inputAddr)
open Crypto.BlsFpNeg.X86_64 (stackAddr)

def workCoordinate (s : Cpu) (y : Bool) : Region := regionSlice (scratch s) (if y then 96 else 0) 96
def workReal (s : Cpu) (y : Bool) : Region := regionSlice (scratch s) (if y then 96 else 0) 48
def workImag (s : Cpu) (y : Bool) : Region := regionSlice (scratch s) ((if y then 96 else 0)+48) 48
def realTemporary (s : Cpu) : Region := regionSlice (scratch s) 192 48
def imagTemporary (s : Cpu) : Region := regionSlice (scratch s) 240 48
def temporary (s : Cpu) : Region := regionSlice (scratch s) 192 96

theorem scratch_valid {base : Val} (c : Invocation base) : (scratch c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1520+288 ≤ 1864; decide)

theorem work_inside {base : Val} (c : Invocation base) {p : Val} :
    (scratch c.cpu).Contains p → (frame c.cpu).Contains p :=
  regionSlice_inside _ _ _ (frame_valid c) (by change 1520+288 ≤ 1864; decide) p

theorem imagTemporary_shape (s : Cpu) : imagTemporary s = ⟨s.regs.get .rsp-344#64+240#64,48⟩ := by
  rw [imagTemporary,scratch_shape]
  rfl

theorem workImag_shape (s : Cpu) (y : Bool) :
    workImag s y = ⟨s.regs.get .rsp-344#64+coordinateOffset y+48#64,48⟩ := by
  rw [workImag,scratch_shape,BitVec.add_assoc]
  cases y <;> rfl

theorem imagTemporary_valid {base : Val} (c : Invocation base) : (imagTemporary c.cpu).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change 240+48 ≤ 288; decide)

theorem workImag_valid {base : Val} (c : Invocation base) (y : Bool) : (workImag c.cpu y).Valid :=
  regionSlice_valid _ _ _ (scratch_valid c) (by change (if y then 96 else 0)+48+48 ≤ 288; cases y <;> decide)

theorem imagTemporary_inside {base : Val} (c : Invocation base) {p : Val} :
    (imagTemporary c.cpu).Contains p → (frame c.cpu).Contains p :=
  fun included => work_inside c (regionSlice_inside _ _ _ (scratch_valid c) (by change 240+48 ≤ 288; decide) p included)

theorem workImag_inside {base : Val} (c : Invocation base) (y : Bool) {p : Val} :
    (workImag c.cpu y).Contains p → (frame c.cpu).Contains p :=
  fun included => work_inside c (regionSlice_inside _ _ _ (scratch_valid c)
    (by change (if y then 96 else 0)+48+48 ≤ 288; cases y <;> decide) p included)

theorem callSlot_valid {base : Val} (c : Invocation base) : (callSlot c.cpu).Valid :=
  regionSlice_valid _ _ _ (frame_valid c) (by change 1512+8 ≤ 1864; decide)

theorem callSlot_temporary {base : Val} (c : Invocation base) :
    (callSlot c.cpu).Disjoint (scratch c.cpu) :=
  regionSlices_disjoint _ _ _ _ _ (frame_valid c) (by decide) (by change 1520+288 ≤ 1864; decide)

def negSite (y : Bool) : Child := if y then .negY else .negX
def mulSite (y : Bool) : Child := if y then .mulY else .mulX

structure NegEntryGeometry {base : Val} (c : Invocation base) (y : Bool) (s : Cpu) : Prop where
  pc : s.rip = Child.negX.base base
  live : s.ms = none
  loaded : ∀ i : Image, Crypto.X86_64.FieldReplay.loaded i.bytes (i.address c.cpu base) s
  source : ⟨inputAddr s,48⟩ = workImag c.cpu y
  target : ⟨resultAddr s,48⟩ = imagTemporary c.cpu
  link : ⟨stackAddr s,8⟩ = callSlot c.cpu
  continuation : s.mem.readSize .q (stackAddr s) = (negSite y).resume base
  modulus : BlsFpNeg.X86_64.memoryWords s (negatePool base).base = BlsFpNeg.modulusWords
  valid : (BlsFpNeg.X86_64.memoryWords s (inputAddr s)).value < BlsFpNeg.modulus

theorem neg_entry {base : Val} (c : Invocation base) {s : Cpu} {y : Bool} (e : NegEntryGeometry c y s) :
    NegCall (Child.negX.base base) c.authority s := by
  refine ⟨e.pc,e.live,e.loaded .negate,?_,c.wx,e.modulus,e.valid,?_,?_⟩
  · refine ⟨(c.rights .negate).code,?_,?_,?_,?_⟩
    · intro j fits
      exact c.readStack _ (workImag_inside c y (e.source ▸
        caller_region_contains_offset _ (e.source.symm ▸ workImag_valid c y) _ fits))
    · intro j fits
      exact c.readConstants _ (.inr (.inr (.inr (.inl (caller_region_contains_offset _ c.negatePoolValid _ fits)))))
    · intro j fits
      exact c.writeStack _ (imagTemporary_inside c (e.target ▸
        caller_region_contains_offset _ (e.target.symm ▸ imagTemporary_valid c) _ fits))
    · intro j fits
      exact c.readStack _ (callSlot_inside c _ (e.link ▸
        caller_region_contains_offset _ (e.link.symm ▸ callSlot_valid c) _ fits))
  · rw [e.continuation]
    exact c.links (negSite y)
  · intro j
    have points : (⟨stackAddr s,8⟩ : Region).Contains (stackAddr s+BitVec.ofNat 64 j.val) :=
      caller_region_contains_offset _ (e.link.symm ▸ callSlot_valid c) _ j.isLt
    exact caller_outside_delta (⟨resultAddr s,48⟩ : Region) (e.target.symm ▸ imagTemporary_valid c) _ (by
    intro collision
    exact callSlot_temporary c _ ⟨e.link ▸ points,
      regionSlice_inside _ _ _ (scratch_valid c) (by change 240+48 ≤ 288; decide) _ (e.target ▸ collision)⟩)

end Crypto.BlsPsi.X86_64.ADX
