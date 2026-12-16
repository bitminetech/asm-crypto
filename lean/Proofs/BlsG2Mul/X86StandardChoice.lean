import Proofs.BlsG2Mul.X86StandardInitStep
import Proofs.BlsG2Mul.X86StandardSelectPreserve
import Proofs.BlsG2Mul.X86StandardPreparedPublic

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 4200000

namespace Crypto.BlsG2Mul.Standard.X86_64
open X86 Crypto.Baseline
open Crypto.X86_64 (DataByte byteView byteView_read64)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.P256.ModMul.X86_64 (readLimbs)
open EthLib.Cryptography.Bls (G1 G2)

def inputPoint (s : Cpu) := decode (readPoint (byteView s.mem) (point s))
def inputScalar (s : Cpu) := (readLimbs s.mem (scalarPtr s)).value
def pick (s : Cpu) (i : Fin 256) := if (inputScalar s).testBit i.val then inputPoint s else G1.zero

variable [BlsG2Double.X86_64.FeatureProfile]
variable {base : Val} {c : Invocation base} {s : Cpu}

theorem Current.input (h : Current c s) : Holds (byteView s.mem) (point c.cpu) (inputPoint c.cpu) :=
  c.canonicalInput.holds.preserve c.sourceValid (fun p hit => h.outside p (by
    rintro (out|st)
    · exact c.disjoint _ ⟨out,hit⟩
    · exact c.stackSource _ ⟨st,hit⟩))

theorem Active.keyValue (a : Active c s) :
    readLimbs s.mem (s.regs.get .r13) = readLimbs c.cpu.mem (scalarPtr c.cpu) := by
  have same (off : Nat) (fit : off+8 ≤ 32) :
      (byteView s.mem).read64 (scalarPtr c.cpu+BitVec.ofNat 64 off) =
        (byteView c.cpu.mem).read64 (scalarPtr c.cpu+BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ c.scalarValid (off+j.val) (by change _ < 32; omega)
    exact a.outside _ (by
      rintro (out|st)
      · exact c.outScalar _ ⟨out,hit⟩
      · exact c.stackScalar _ ⟨st,hit⟩)
  have w : (byteView s.mem).read64 (scalarPtr c.cpu) = (byteView c.cpu.mem).read64 (scalarPtr c.cpu) := by simpa using same 0 (by decide)
  have x : (byteView s.mem).read64 (scalarPtr c.cpu+8#64) = (byteView c.cpu.mem).read64 (scalarPtr c.cpu+8#64) := same 8 (by decide)
  have y : (byteView s.mem).read64 (scalarPtr c.cpu+16#64) = (byteView c.cpu.mem).read64 (scalarPtr c.cpu+16#64) := same 16 (by decide)
  have z : (byteView s.mem).read64 (scalarPtr c.cpu+24#64) = (byteView c.cpu.mem).read64 (scalarPtr c.cpu+24#64) := same 24 (by decide)
  simp only [readLimbs,byteView_read64,a.key,w,x,y,z]


theorem Active.scalarRead (a : Active c s) (i : Fin 256) (p : Val)
    (hit : DataByte ⟨false,scalarLimb s i,8⟩ p) : canonical p = true ∧ c.authority.readable p := by
  obtain ⟨j,hj,rfl⟩ := hit
  change j < 8 at hj
  apply c.readScalar
  change (scalarRegion c.cpu).Contains (scalarLimb s i + BitVec.ofNat 64 j)
  rw [scalarLimb,a.key,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.scalarValid _ (by change _ < 32; omega)

theorem Active.rights (a : Active c s) : SelectorRights c.authority s := by
  have dest (w : Bool) (i : Fin 36) (p : Val)
      (hit : DataByte ⟨w,s.regs.get .rsp + BitVec.ofNat 64 (i.val*8) + 288#64,8⟩ p) :
      (Slot.selected.region c.cpu).Contains p := by
    obtain ⟨j,hj,rfl⟩ := hit
    change j < 8 at hj
    change (Slot.selected.region c.cpu).Contains
      (s.regs.get .rsp + BitVec.ofNat 64 (i.val*8) + 288#64 + BitVec.ofNat 64 j)
    rw [a.sp,BitVec.add_assoc (work c.cpu) _ 288#64,BitVec.add_comm _ 288#64,
      ← BitVec.add_assoc (work c.cpu) 288#64,BitVec.add_assoc,← BitVec.ofNat_add]
    exact caller_region_contains_offset _ c.selected_valid _ (by change _ < 288; omega)
  refine ⟨fun i p hit => c.slot_read .selected p (dest false i p hit),
    fun i p hit => c.slot_write .selected p (dest true i p hit),?_⟩
  intro i p hit
  obtain ⟨j,hj,rfl⟩ := hit
  change j < 8 at hj
  apply c.readSource
  change (pointRegion (point c.cpu)).Contains
    (s.regs.get .rbp + BitVec.ofNat 64 (i.val*8) + BitVec.ofNat 64 j)
  rw [a.src,BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_contains_offset _ c.sourceValid _ (by change _ < 288; omega)

theorem Invocation.selectPC (d : Invocation base) : canonical (base+682#64) = true :=
  (d.access.code 682 (by decide +kernel)).1

theorem Invocation.loopPC (d : Invocation base) : canonical (base+332#64) = true :=
  (d.access.code 332 (by decide +kernel)).1

structure Choice (c : Invocation base) (s : Cpu) (i : Fin 256) : Prop where
  run : Path c.cpu c.authority s (preparedSelectorTrace s) (preparedSelector s)
  active : Active c (preparedSelector s)
  pc : (preparedSelector s).rip = base+725#64
  counter : (preparedSelector s).regs.get .r12 = BitVec.ofNat 64 i.val
  value : Holds (byteView (preparedSelector s).mem) (Slot.selected.addr c.cpu) (pick c.cpu i)
  frame : ∀ p, ¬(Slot.selected.region c.cpu).Contains p →
    (byteView (preparedSelector s).mem).cells p = (byteView s.mem).cells p

attribute [local irreducible] preparedSelector

theorem Active.choose (a : Active c s) (i : Fin 256)
    (pc : s.rip = base+654#64) (idx : s.regs.get .r12 = BitVec.ofNat 64 i.val)
    (zero : Holds (byteView s.mem) (Slot.selected.addr c.cpu) G1.zero) : Choice c s i := by
  have dest : s.regs.get .rsp + 288#64 = Slot.selected.addr c.cpu := congrArg (· + 288#64) a.sp
  obtain ⟨run,h⟩ := prepared_selector s i pc a.live idx a.code ⟨c.access.code,c.wx⟩ (a.scalarRead i)
    c.selectPC a.rights (by rw [dest]; exact c.selected_valid) (by rw [a.src];exact c.sourceValid)
    (by rw [dest,a.src];exact c.slot_away .selected c.disjoint c.stackSource)
  have frame := h.frame
  rw [dest] at frame
  refine ⟨Path.wrapper (c := c) run,a.advanceSlot .selected h.live h.sp
    (h.stable _ (by decide) (by decide) (by decide) (by decide))
    (h.stable _ (by decide) (by decide) (by decide) (by decide))
    (h.stable _ (by decide) (by decide) (by decide) (by decide)) frame,h.pc,
    (h.stable _ (by decide) (by decide) (by decide) (by decide)).trans idx,?_,frame⟩
  have value := h.value
  rw [dest,a.keyValue,a.src] at value
  unfold Holds
  rw [value,pick,inputScalar]
  split
  · exact a.toCurrent.input
  · exact zero

#print axioms Active.choose
end Crypto.BlsG2Mul.Standard.X86_64
