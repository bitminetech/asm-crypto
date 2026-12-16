import Proofs.BlsG2Mul.ARMChooseMemory
import Proofs.BlsG2Mul.ARMInitStep

set_option autoImplicit false
set_option maxHeartbeats 4800000
set_option maxRecDepth 18000

namespace Crypto.BlsG2Mul.ARM64
open Arm64 (State)
open Crypto.Poly1305 (Word)
open Crypto.BlsG2Double (pointRegion pointValue readPoint decode)
open Crypto.ARM64.Imported (caller_region_read caller_region_write caller_outside_delta caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells writeWords_outside)
open Crypto.P256.ModAdd.ARM64 (readLimbs)
open EthLib.Cryptography.Bls (G1 G2)

def inputPoint (s : State) := decode (readPoint s.mem (point s))
def inputScalar (s : State) := (readLimbs s.mem (scalar s)).value
def pick (s : State) (i : Fin 256) := if (inputScalar s).testBit i.val then inputPoint s else G1.zero

variable {base : Word} {c : Invocation base} {s : State}

theorem Current.input (h : Current c s) : Holds s.mem (point c.cpu) (inputPoint c.cpu) :=
  c.canonical.holds.preserve c.sourceValid (fun p hit => h.outside p (by
    rintro (out|st)
    · exact c.disjoint _ ⟨out,hit⟩
    · exact c.stackSource _ ⟨st,hit⟩))

theorem Active.bit (a : Active c s) (i : Fin 256) : scalarBit s i = (inputScalar c.cpu).testBit i.val := by
  have same (off : Nat) (fit : off+8 ≤ 32) :
      s.mem.read64 (scalar c.cpu+BitVec.ofNat 64 off) =
        c.cpu.mem.read64 (scalar c.cpu+BitVec.ofNat 64 off) := by
    apply read64_eq_of_cells
    intro j
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    have hit := caller_region_contains_offset _ c.scalarValid (off+j.val) (by change _ < 32; omega)
    exact a.outside _ (by
      rintro (out|st)
      · exact c.outScalar _ ⟨out,hit⟩
      · exact c.stackScalar _ ⟨st,hit⟩)
  have w : s.mem.read64 (scalar c.cpu) = c.cpu.mem.read64 (scalar c.cpu) := by simpa using same 0 (by decide)
  have x : s.mem.read64 (scalar c.cpu+8#64) = c.cpu.mem.read64 (scalar c.cpu+8#64) := same 8 (by decide)
  have y : s.mem.read64 (scalar c.cpu+16#64) = c.cpu.mem.read64 (scalar c.cpu+16#64) := same 16 (by decide)
  have z : s.mem.read64 (scalar c.cpu+24#64) = c.cpu.mem.read64 (scalar c.cpu+24#64) := same 24 (by decide)
  simp only [scalarBit,inputScalar,readLimbs,a.key,w,x,y,z]

theorem Active.access (a : Active c s) (i : Fin 256) :
    s.mem.canRead (scalarAddr s i) 8 = true ∧
    (∀ j, j < 36 → s.mem.canRead (s.sp+288#64+offset j) 8 = true ∧
      s.mem.canRead (s.readReg64 .x20+offset j) 8 = true ∧ s.mem.canWrite (s.sp+288#64+offset j) 8 = true) ∧
    SourceApart (s.sp+288#64) (s.readReg64 .x20) := by
  unfold BlsG1Mul.ARM64.scalarAddr
  rw [a.key,a.sp,a.src]
  refine ⟨a.context.readable _ _ (caller_region_read _ _ c.scalarValid c.readScalar (8 * (i.val/64)) 8
    (by change _ ≤ 32; omega)),?_,sourceApart_of_disjoint _ _ c.selected_valid c.sourceValid ?_⟩
  · intro j hi
    have fit : 8*j+8 ≤ 288 := by omega
    exact ⟨a.context.readable _ _ (caller_region_read _ _ c.selected_valid (c.slot_read .selected) (8*j) 8 fit),
      a.context.readable _ _ (caller_region_read _ _ c.sourceValid c.readSource (8*j) 8 fit),
      a.context.writable _ _ (caller_region_write _ _ c.selected_valid (c.slot_write .selected) (8*j) 8 fit)⟩
  · exact fun p h => c.stackSource _ ⟨c.selected_inside p h.1,h.2⟩

structure Choice (c : Invocation base) (s : State) (i : Fin 256) : Prop where
  run : LinkedExecution base s (chosenEvents s) (chosen s)
  active : Active c (chosen s)
  pc : (chosen s).pc = base+372#64
  counter : (chosen s).readReg64 .x21 = BitVec.ofNat 64 i.val
  value : Holds (chosen s).mem (Slot.selected.addr c.cpu) (pick c.cpu i)
  frame : ∀ p, ¬(Slot.selected.region c.cpu).Contains p → (chosen s).mem.cells p = s.mem.cells p

theorem Active.choose (a : Active c s) (i : Fin 256)
    (pc : s.pc = base+316#64) (idx : s.readReg64 .x21 = BitVec.ofNat 64 i.val)
    (zero : Holds s.mem (Slot.selected.addr c.cpu) G1.zero) : Choice c s i := by
  obtain ⟨read,access,away⟩ := a.access i
  obtain ⟨run,sel⟩ := choose_replay i pc (a.images .wrapper) a.live idx read access away
  obtain ⟨mem,val⟩ := choose_memory s i idx read access away
  rw [a.sp] at mem
  rw [a.sp,a.src,a.bit i] at val
  have frame (p : Word) (hp : ¬(Slot.selected.region c.cpu).Contains p) :
      (chosen s).mem.cells p = s.mem.cells p := by
    rw [mem]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.selected_valid p hp)
  have stable := a.toCurrent.advance run (fun p hit => frame p (fun q => hit (.inr (c.selected_inside p q))))
  refine ⟨run,⟨stable,sel.stack.trans a.sp,sel.output.trans a.res,sel.point.trans a.src,
    sel.scalar.trans a.key,sel.status.trans a.live,fun p hp => (frame p (fun hit => c.selected_saved p
      ⟨hit,hp⟩)).trans (a.slots p hp)⟩,?_,sel.index.trans idx,?_,frame⟩
  · rw [sel.pc,pc,BitVec.add_assoc]; rfl
  · unfold pick
    split
    · rename_i h
      rw [if_pos h] at val
      exact val.trans a.input
    · rename_i h
      rw [if_neg h] at val
      exact val.trans zero

#print axioms Active.choose
end Crypto.BlsG2Mul.ARM64
