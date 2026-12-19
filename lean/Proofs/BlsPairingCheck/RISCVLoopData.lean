import Proofs.BlsPairingCheck.RISCVLoopBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.RISCV64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open Crypto.RISCV64 (CPU Instruction)
open Crypto.AES128CTR.RISCV64 (runDecoded)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.RISCV64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.RISCV64 (ScopedPermissions allPerm_eq_of_perm)
open Crypto.BlsFp12Frobenius.RISCV64 (nativeEvents)

variable {start s t u : Crypto.RISCV64.CPU} {sc : BorrowScope} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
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

theorem Travel.double (v : Travel start l s) (p : Word)
    (read : (Crypto.RISCV64.Access.read p .double).permitted start.mem = true) :
    (Crypto.RISCV64.Access.read p .double).permitted s.mem = true := by
  simp only [Crypto.RISCV64.Access.permitted,Bool.and_eq_true] at read ⊢
  exact ⟨read.1,v.range _ _ read.2⟩

/-- Loader facts for the nested Miller image and its literal pools. -/
structure LoopTable (start s : Crypto.RISCV64.CPU) (l : Layout) (k : Nat)
    (m : Arm64.Memory) : Prop where
  point : ∀ add, BlsMillerLoop.RISCV64.PointTable (l.loop k) (BlsMillerLoop.RISCV64.stack s) s add m
  pointRead : ∀ add, BlsMillerLoop.RISCV64.PointReads s add start
  square : BlsMillerLoop.RISCV64.SquareTable (l.loop k) (BlsMillerLoop.RISCV64.stack s) (BlsMillerLoop.RISCV64.anchor s (BlsMillerLoop.RISCV64.squareBase s.pc)) m
  line : BlsMillerLoop.RISCV64.LineTable (l.loop k) (BlsMillerLoop.RISCV64.stack s) (BlsMillerLoop.RISCV64.anchor s (BlsMillerLoop.RISCV64.lineBase s.pc)) m
  readSquare : ∀ t : Crypto.RISCV64.CPU, t.pc = BlsMillerLoop.RISCV64.squareBase s.pc → ∀ p, BlsFp12Square.RISCV64.constants t p → start.mem.canRead p 1 = true
  readLine : ∀ t : Crypto.RISCV64.CPU, t.pc = BlsMillerLoop.RISCV64.lineBase s.pc → ∀ p, BlsFp12MulLineStandard.RISCV64.constants t p → start.mem.canRead p 1 = true
  one : BlsMillerLoop.OnePool (l.loop k) (BlsMillerLoop.RISCV64.stack s) m (BlsMillerLoop.RISCV64.poolAddr s.pc)
  reads : Allows (fun p => start.mem.canRead p 1 = true) (copiedRegion (BlsMillerLoop.RISCV64.poolAddr s.pc) 6)
  area : BlsMillerLoop.Protected (l.loop k) (BlsMillerLoop.RISCV64.stack s) ⟨(BlsMillerLoop.RISCV64.xAddr s.pc),8⟩
  value : m.read64 (BlsMillerLoop.RISCV64.xAddr s.pc) = BlsMillerLoop.parameter
  param : (Crypto.RISCV64.Access.read (BlsMillerLoop.RISCV64.xAddr s.pc) .double).permitted start.mem = true
  oneAligned : (BlsMillerLoop.RISCV64.poolAddr s.pc).toNat % 8 = 0
  suffix : ∀ t : CPU, t.pc = BlsMillerLoop.RISCV64.stepBase true s.pc →
    BlsMillerAdd.RISCV64.Suffix (BlsMiller.RISCV64.sumAnchor t).pc m
  squareSuffix : ∀ t : CPU, t.pc = BlsMillerLoop.RISCV64.squareBase s.pc → BlsMillerLoop.RISCV64.SquareSuffix t m

structure LoopData (start : Crypto.RISCV64.CPU) (sc : BorrowScope) (l : Layout) : Prop where
  table : ∀ (s : Crypto.RISCV64.CPU) (k : Nat), s.pc = millerBase start.pc →
    s.reg 2 = (stack start).child → 0 < k → k ≤ 4 →
    ∀ m, Keeps l (stack start).full (memory start) m → LoopTable start s l k m
  ram : RAM l (stack start)
  placement : ∀ s : CPU, s.pc = millerBase start.pc → Nonempty (BlsMillerLoop.RISCV64.Placement s sc)

theorem ChildEntry.miller_entry (h : ChildEntry start sc l i k .miller s) (d : LoopData start sc l)
    (v : Travel start l s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.RISCV64.Entry s := by
  have t := d.table s k h.target h.stack pos small (memory s) v.kept
  have a : MillerArgs l k s := h.args
  have buf := a.buffers small
  have access := h.loop_access pos small
  have aligned := h.loop_aligned small
  have ram := h.loop_ram d.ram small
  obtain ⟨place⟩ := d.placement s h.target
  rw [buf] at access aligned ram
  constructor
  · exact h.loop_fits
  · rw [buf];exact access
  · rw [buf]
    exact ⟨⟨s,rfl⟩,aligned,h.loop_child⟩
  · rw [buf]
    refine ⟨le_rfl,t.point,?_,BlsMillerLoop.Preserves.refl _ _ _,t.suffix⟩
    intro add
    have z := t.pointRead add
    exact ⟨fun op i a f => v.double _ (z.pool op i a f),
      fun i a f => v.double _ (z.neg i a f),
      fun g i a f => v.double _ (z.one g i a f)⟩
  · rw [buf]
    exact ⟨by change 2528 ≤ 2784;decide,t.square,t.line,
      fun c pc p hit => v.reads p (t.readSquare c pc p hit),
      fun c pc p hit => v.reads p (t.readLine c pc p hit),BlsMillerLoop.Preserves.refl _ _ _,⟨sc,place⟩,ram,t.squareSuffix⟩
  · rw [buf];exact t.one
  · exact fun p hit => v.reads p (t.reads p hit)
  · rw [buf];exact ⟨t.area,t.value,v.double _ t.param⟩
  · exact h.placed.miller h.target
  · exact t.oneAligned
  · rw [h.link];exact h.returned

#print axioms Travel.range
#print axioms Travel.double
#print axioms ChildEntry.miller_entry

end Crypto.BlsPairingCheck.RISCV64
