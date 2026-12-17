import Proofs.KzgG1Fft.X86Bank
import Proofs.X86_64.Memory

set_option autoImplicit false
namespace Crypto.Kzg.G1Fft.X86_64
open X86
open Crypto.Baseline (Address Region)
open Crypto.Kzg.BatchInverse (Outside Stack load_same)
open Crypto.X86_64 (byteView byteView_read64 byteView_write64 read64_write64)
open Cursor (word)
variable {s t : Cpu} {r : Request} {f : Stack} {c : Cursor} {i : Nat}

abbrev view (s : Cpu) := byteView s.mem

def savedPtr (f : Stack) (i : Nat) : Region := ⟨f.low + word i,8⟩

theorem savedPtr_eq (f : Stack) (i : Nat) :
    savedPtr f i = f.part (f.child + i) 8 := (f.base i 8).symm

structure Cell (f : Stack) (i : Nat) : Prop where
  valid : (savedPtr f i).Valid
  inside : ∀ p, (savedPtr f i).Contains p → f.area.Contains p
  saved : (savedPtr f i).Disjoint f.savedArea
  above : f.callee.Disjoint (savedPtr f i)
  localData : ∀ d n, d+n ≤ 320 → (savedPtr f i).Disjoint (localSlot f d n)

theorem cell (l : Layout r f) (biasEq : bias f = 16) (hi : i ≤ 8) : Cell f i := by
  have lim := l.fits
  have ok : f.child + i+8 ≤ f.bytes := by unfold Stack.bytes;omega
  constructor
  · rw [savedPtr_eq];exact l.good.extent _ _ ok
  · rw [savedPtr_eq];exact l.good.inside _ _ ok
  · rw [savedPtr_eq];exact l.good.separate _ _ _ _ (by unfold Stack.bytes;omega) (by unfold Stack.bytes;omega)
  · rw [savedPtr_eq];exact l.good.separate _ _ _ _ (by omega) ok
  · intro d n hn
    rw [savedPtr_eq,local_eq]
    exact l.good.separate _ _ _ _ (by omega) (by unfold Stack.bytes;omega)

theorem Cell.away (a : Cell f i) (l : Layout r f) (hc : c.Valid r.k) (op : Site) :
    (savedPtr f i).Disjoint (op.dest r f c) := by
  cases op
  · exact a.localData 288 32 (by decide)
  · exact a.localData 0 144 (by decide)
  · exact a.localData 144 144 (by decide)
  · exact fun p h => l.apart p (.inr (l.valid.dataSlot hc.hi p h.2)) (a.inside p h.1)
  · exact a.localData 144 144 (by decide)

theorem Cell.kept (a : Cell f i) (l : Layout r f) (hc : c.Valid r.k) (op : Site)
    (e : Frame f (op.dest r f c) (view s) (view t)) :
    t.mem.readSize .q (savedPtr f i).base = s.mem.readSize .q (savedPtr f i).base := by
  have eq := load_same _ a.valid 0 (by change 0+8 ≤ 8;decide)
    (fun p hp => e p (fun q => a.above p ⟨q,hp⟩) (fun q => a.away l hc op p ⟨hp,q⟩))
  simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl,BitVec.add_zero,view,← byteView_read64] using eq

theorem Cell.write (a : Cell f i) (m : Arm64.Memory) (w : Address) :
    Outside (savedPtr f i) m (m.write64 (savedPtr f i).base w) :=
  fun p hp => Crypto.ARM64.Imported.write64_cells_outside _ _ _ _
    (Crypto.ARM64.Imported.caller_outside_delta _ a.valid p hp)

theorem read_before (l : Layout r f) (a : Cell f 0) (b : Cell f 8) (m : Arm64.Memory) (w : Address) :
    (m.write64 (f.low + 8#64) w).read64 f.low = m.read64 f.low := by
  have sep : (savedPtr f 0).Disjoint (savedPtr f 8) := by
    rw [savedPtr_eq,savedPtr_eq]
    have := l.fits
    exact l.good.separate _ _ _ _ (by omega) (by unfold Stack.bytes;omega)
  simpa [savedPtr,word] using load_same _ a.valid 0 (by change 0+8 ≤ 8;decide)
    (fun p hp => b.write m w p (fun q => sep p ⟨hp,q⟩))

theorem record_result (l : Layout r f) (g : Registers r f s)
    (e : t.mem = record s (word c.lo) (word c.hi)) :
    Pointers r f t c true ∧ Outside f.area (view s) (view t) ∧ ∀ p, f.savedArea.Contains p → (view t).cells p = (view s).cells p := by
  have a := cell l g.space (i := 0) (by decide)
  have b := cell l g.space (i := 8) (by decide)
  have eq : view t = ((view s).write64 f.low (loSlot r c).base).write64 (f.low + 8#64) (hiSlot r c).base := by
    simp only [view,e,record,g.stack,g.vals,byteView_write64,loSlot,hiSlot,pointSlot,
      Crypto.HMACSHA256.regionSlice,Request.state,word,BitVec.ofNat_mul]
    rw [BitVec.mul_comm _ 144#64,BitVec.mul_comm _ 144#64,BitVec.add_comm _ r.vals,BitVec.add_comm _ r.vals]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rw [byteView_read64,show byteView t.mem = _ from eq,read_before l a b,view,
      ← byteView_write64,← byteView_read64,read64_write64]
  · rw [byteView_read64,show byteView t.mem = _ from eq,view,← byteView_write64,← byteView_write64,
      ← byteView_read64,read64_write64]
  · rw [eq]
    simpa [savedPtr,word] using ((a.write (view s) (loSlot r c).base).widen a.inside).trans
      ((b.write _ (hiSlot r c).base).widen b.inside)
  · rw [eq]
    intro p hp
    refine (b.write ((view s).write64 f.low (loSlot r c).base) (hiSlot r c).base p
      (fun h => b.saved p ⟨h,hp⟩)).trans ?_
    simpa [savedPtr,word] using a.write (view s) (loSlot r c).base p (fun h => a.saved p ⟨h,hp⟩)

#print axioms record_result
end Crypto.Kzg.G1Fft.X86_64
