import Proofs.BlsPairingCheck.ARMLoopBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.ARM64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.ARM64.Imported (runDecoded addWithCarry64_add)
open Crypto.Poly1305.ARM64 (addImm)
open Crypto.BlsFp12Conjugate.ARM64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.ARM64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)

variable {start s t u : Arm64.State} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMiller (Allows)
open Crypto.ARM64.Imported (allPerm_true_iff)

theorem Travel.range (v : Travel start l s) (p : Word) (n : Nat)
    (read : start.mem.canRead p n = true) : s.mem.canRead p n = true := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    change ((_ && _) && (_ && _)) = true at read ⊢
    simp only [Bool.and_eq_true] at read
    have head : start.mem.canRead p 1 = true := by
      simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
        Bool.and_true,Bool.and_eq_true]
      exact ⟨read.1.1,read.2.1⟩
    have first := v.reads p head
    have rest := ih (p + 1#64) (by
      unfold Arm64.Memory.canRead
      simp only [Bool.and_eq_true]
      exact ⟨read.1.2,read.2.2⟩)
    simp only [Arm64.Memory.canRead,Arm64.Memory.allPerm,Arm64.Memory.allNoLazyFree,
      Bool.and_true,Bool.and_eq_true] at first
    unfold Arm64.Memory.canRead at rest
    simp only [Bool.and_eq_true] at rest ⊢
    exact ⟨⟨first.1,rest.1⟩,first.2,rest.2⟩

/-- Loader facts for the nested Miller image and its literal pools. -/
structure LoopTable (start s : Arm64.State) (l : Layout) (k : Nat)
    (m : Arm64.Memory) : Prop where
  point : ∀ add, BlsMillerLoop.ARM64.PointTable (l.loop k) (BlsMillerLoop.ARM64.stack s) (millerBase start.pc) add m
  pointRead : ∀ add, BlsMillerLoop.ARM64.PointReads (millerBase start.pc) add start
  square : BlsMillerLoop.ARM64.SquareTable (l.loop k) (BlsMillerLoop.ARM64.stack s) (millerBase start.pc) m
  line : BlsMillerLoop.ARM64.LineTable (l.loop k) (BlsMillerLoop.ARM64.stack s) (millerBase start.pc) m
  readSquare : ∀ p, BlsFp12Square.ARM64.constantMember (BlsMillerLoop.ARM64.squareBase (millerBase start.pc)) p → start.mem.canRead p 1 = true
  readLine : ∀ p, BlsFp12MulLineStandard.ARM64.constantMember (BlsMillerLoop.ARM64.lineBase (millerBase start.pc)) p → start.mem.canRead p 1 = true
  one : BlsMillerLoop.OnePool (l.loop k) (BlsMillerLoop.ARM64.stack s) m (BlsMillerLoop.ARM64.poolAddr (millerBase start.pc))
  reads : Allows (fun p => start.mem.canRead p 1 = true) (copiedRegion (BlsMillerLoop.ARM64.poolAddr (millerBase start.pc)) 6)
  area : BlsMillerLoop.Protected (l.loop k) (BlsMillerLoop.ARM64.stack s) ⟨(BlsMillerLoop.ARM64.xAddr (millerBase start.pc)),8⟩
  value : m.read64 (BlsMillerLoop.ARM64.xAddr (millerBase start.pc)) = BlsMillerLoop.parameter
  param : start.mem.canRead (BlsMillerLoop.ARM64.xAddr (millerBase start.pc)) 8 = true
  links : ∀ j : BlsMillerLoop.ARM64.Site, ((millerBase start.pc) + BitVec.ofNat 64 (j.offset + 4)).toNat % 4 = 0

structure LoopData (start : Arm64.State) (l : Layout) : Prop where
  table : ∀ (s : Arm64.State) (k : Nat), s.pc = millerBase start.pc →
    s.sp = (stack start).child → 0 < k → k ≤ 4 →
    ∀ m, Keeps l (stack start).full (memory start) m → LoopTable start s l k m

theorem ChildEntry.miller_entry (h : ChildEntry start l i k .miller s) (d : LoopData start l)
    (v : Travel start l s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.ARM64.Entry (millerBase start.pc) s := by
  have t := d.table s k h.target h.stack pos small (memory s) v.kept
  have a : MillerArgs l k s := h.args
  have buf := a.buffers small
  have access := h.loop_access pos small
  have aligned := h.loop_aligned small
  rw [buf] at access aligned
  constructor
  · exact h.loop_fits
  · rw [buf];exact access
  · rw [buf]
    exact ⟨⟨s,rfl⟩,aligned,h.loop_child,fun j => h.placed (.miller j),t.links⟩
  · rw [buf]
    refine ⟨le_rfl,t.point,?_,BlsMillerLoop.Preserves.refl _ _ _⟩
    intro add
    have z := t.pointRead add
    exact ⟨fun p g => v.reads p (z.pool p g),
      fun p g => v.reads p (z.squared p g),
      fun op p g => v.reads p (z.square op p g),
      fun p g => v.reads p (z.neg p g),
      fun a p g => v.reads p (z.one a p g)⟩
  · rw [buf]
    exact ⟨by change 2416 ≤ 2816;decide,t.square,t.line,
      fun p hit => v.reads p (t.readSquare p hit),
      fun p hit => v.reads p (t.readLine p hit),BlsMillerLoop.Preserves.refl _ _ _⟩
  · rw [buf];exact t.one
  · exact fun p hit => v.reads p (t.reads p hit)
  · rw [buf];exact ⟨t.area,t.value,v.range _ 8 t.param⟩
  · exact h.target
  · exact h.spAligned
  · rw [h.link];exact h.returned
  · exact h.live

#print axioms Travel.range
#print axioms ChildEntry.miller_entry

end Crypto.BlsPairingCheck.ARM64
