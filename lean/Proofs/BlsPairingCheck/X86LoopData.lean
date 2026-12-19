import Proofs.BlsPairingCheck.X86LoopBounds

set_option autoImplicit false
set_option maxRecDepth 23000
set_option maxHeartbeats 3200000

namespace Crypto.BlsPairingCheck.X86_64

open Crypto.Poly1305 (Word)
open Crypto.Baseline (Region)

open X86
open Crypto.ChaCha20.X86_64 (execute fromReg)
open Crypto.KzgBitReversal.X86_64 (move)
open Crypto.BlsMillerLoop (Stack Dispatch Within Unchanged)
open Crypto.BlsMillerLoop.X86_64 (Carried Returned entered entered_saved call_sp)
open Crypto.Baseline (BorrowScope Authority)
open Crypto.ARM64.Imported (caller_region_contains_offset read8_of_cell)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
variable [FeatureProfile]
open Crypto.BlsMillerLoop.X86_64 (CanRead CanWrite)
open Crypto.BlsFp6Mul.X86_64 (Subset)

variable {start s t u : X86.Cpu} {auth : Authority} {l : Layout} {es : Trace} {i n k : Nat} {site : Site}
open Crypto.BlsFp12Conjugate (copiedRegion)
open Crypto.BlsMiller (Allows)
open Crypto.ARM64.Imported (allPerm_true_iff)
open scoped Crypto.BlsMillerLoop.X86_64

/-- Loader facts for the nested Miller image and its literal pools. -/
structure LoopTable (start s : X86.Cpu) (auth : Authority) (l : Layout) (k : Nat)
    (m : Arm64.Memory) : Prop where
  point : ∀ add, BlsMillerLoop.X86_64.PointTable (l.loop k) (BlsMillerLoop.X86_64.stack s) s add m
  pointRead : ∀ add, BlsMillerLoop.X86_64.PointReads s add auth
  square : BlsMillerLoop.X86_64.SquareTable (l.loop k) (BlsMillerLoop.X86_64.stack s) (BlsMillerLoop.X86_64.anchor s (BlsMillerLoop.X86_64.squareBase s.rip)) m
  line : BlsMillerLoop.X86_64.LineTable (l.loop k) (BlsMillerLoop.X86_64.stack s) (BlsMillerLoop.X86_64.anchor s (BlsMillerLoop.X86_64.lineBase s.rip)) m
  readSquare : ∀ t : X86.Cpu, t.rip = BlsMillerLoop.X86_64.squareBase s.rip → ∀ p, BlsFp12Square.X86_64.constants t p → CanRead auth p
  readLine : ∀ t : X86.Cpu, t.rip = BlsMillerLoop.X86_64.lineBase s.rip → ∀ p, BlsFp12MulLineStandard.X86_64.constants t p → CanRead auth p
  one : BlsMillerLoop.OnePool (l.loop k) (BlsMillerLoop.X86_64.stack s) m (BlsMillerLoop.X86_64.poolAddr s.rip)
  reads : Allows (CanRead auth) (copiedRegion (BlsMillerLoop.X86_64.poolAddr s.rip) 6)
  area : BlsMillerLoop.Protected (l.loop k) (BlsMillerLoop.X86_64.stack s) ⟨(BlsMillerLoop.X86_64.xAddr s.rip),8⟩
  value : m.read64 (BlsMillerLoop.X86_64.xAddr s.rip) = BlsMillerLoop.parameter
  param : ∀ j < 8, CanRead auth ((BlsMillerLoop.X86_64.xAddr s.rip) + BitVec.ofNat 64 j)
  targets : ∀ site : BlsMillerLoop.X86_64.Site, canonical (s.rip + BitVec.ofInt 64 site.delta) = true
  links : ∀ site : BlsMillerLoop.X86_64.Site, canonical (s.rip + BitVec.ofNat 64 (site.offset + 5)) = true

structure LoopData (start : X86.Cpu) (auth : Authority) (l : Layout) : Prop where
  table : ∀ (s : X86.Cpu) (k : Nat), s.rip = millerBase start.rip →
    s.regs.get .rsp = (stack start).child → 0 < k → k ≤ 4 →
    ∀ m, Keeps l (stack start).full (memory start) m → LoopTable start s auth l k m
  code : CodeFixed l start

theorem ChildEntry.miller_entry (h : ChildEntry start auth l i k .miller s) (d : LoopData start auth l)
    (v : Travel start l s) (pos : 0 < k) (small : k ≤ 4) :
    BlsMillerLoop.X86_64.Entry s auth := by
  have t := d.table s k h.target h.stack pos small (memory s) v.kept
  have a : MillerArgs l k s := h.args
  have buf := a.buffers small
  have access := h.loop_access pos small
  have aligned := h.loop_aligned small
  obtain ⟨protectedLink,reads⟩ := h.loop_link small
  rw [buf] at access aligned
  constructor
  · exact h.loop_fits
  · rw [buf];exact access
  · rw [buf]
    exact ⟨⟨s,rfl⟩,aligned,h.loop_child,t.targets,t.links⟩
  · rw [buf]
    refine ⟨le_rfl,t.point,?_,BlsMillerLoop.Preserves.refl _ _ _⟩
    exact t.pointRead
  · rw [buf]
    exact ⟨by change 2344 ≤ 2712;decide,t.square,t.line,
      t.readSquare,
      t.readLine,BlsMillerLoop.Preserves.refl _ _ _⟩
  · rw [buf];exact t.one
  · exact t.reads
  · rw [buf];exact ⟨t.area,t.value,t.param⟩
  · exact h.loop_placed
  · exact h.live
  · rw [buf]
    intro j off fit write
    rw [miller_bytes start s] at fit
    apply d.code (.miller j) off fit
    rw [← miller_address (show s.rip = millerBase start.rip from h.target)]
    exact .inr (h.access.frame.loop_write h.loop_inside pos small write)
  · exact protectedLink
  · exact reads
  · rw [h.link];exact h.returned

#print axioms ChildEntry.miller_entry

end Crypto.BlsPairingCheck.X86_64
