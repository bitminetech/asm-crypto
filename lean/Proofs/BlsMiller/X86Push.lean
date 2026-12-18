import Proofs.BlsMiller.X86Fragments

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 2400000
namespace Crypto.BlsMiller.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (byteView byteView_write64 Event)
open Crypto.X86_64.Linked (CodeAuthority LinkedReplay)
open Crypto.X86_64.FieldReplay (fetch_loaded decodeAt)
open Crypto.BlsG2Double.X86_64 (FeatureProfile hasADX)
open Crypto.ARM64.Imported (caller_outside_delta write64_cells_outside caller_region_contains_offset)
open Crypto.BlsFp6Neg (fp2_bytes_agree)
open Crypto.Keccak256 (byteLength)
open Crypto.HMACSHA256.X86_64 (PermittedAccesses)

structure Pushed (l : Layout) (s child : Cpu) : Prop where
  same : ∀ p, ¬l.spill.Contains p → (byteView child.mem).cells p = (byteView s.mem).cells p

variable {l : Layout} {s child out start : Cpu} {own site : Nat} {stage : Stage}
  {k : Bool} {a : Authority} {link : Val}

theorem Pushed.slot (h : Pushed l s child) (v : l.Valid) {idx : Slot} (ok : l.fits idx) :
    slotValue l (byteView child.mem) idx = slotValue l (byteView s.mem) idx := by
  unfold slotValue
  rw [fp2_bytes_agree _ (byteView s.mem) (base := (l.slot idx).base) (Layout.slot_valid v ok)
    (fun p hit => h.same p (fun spill => Layout.spill_separate v ok p ⟨spill,hit⟩))]

theorem Pushed.scalar (h : Pushed l s child) (v : l.Valid) :
    scalarValue l (byteView child.mem) = scalarValue l (byteView s.mem) := by
  unfold scalarValue
  rw [fp2_bytes_agree _ (byteView s.mem) v.scalar
    (fun p hit => h.same p (fun spill => v.scalarSpill p ⟨spill,hit⟩))]

theorem Pushed.inputs (h : Pushed l s child) (v : l.Valid)
    (r : Operands l stage (byteView s.mem)) : Operands l stage (byteView child.mem) := by
  refine ⟨r.leftFit,r.rightFit,?_,?_,?_⟩
  · rw [h.slot v r.leftFit]; exact r.left
  · rw [h.slot v r.rightFit]; exact r.right
  · rw [h.scalar v]; exact r.scalar

theorem Pushed.effect (h : Pushed l s child) (v : l.Valid) (p : Ports l stage)
    (r : StageEffect l stage (byteView child.mem) (byteView out.mem)) :
    StageEffect l stage (byteView s.mem) (byteView out.mem) := by
  refine ⟨r.fits,r.writable,?_,fun q ns no => (r.frame q ns no).trans (h.same q ns)⟩
  rw [r.output,h.slot v p.left,h.slot v p.right,h.scalar v]

variable [FeatureProfile]

theorem Context.link_space (ctx : Context k start a l own s) : 8 + 0 ≤ l.spill.bytes :=
  Nat.le_trans (by decide : 8 + 0 ≤ 320) ctx.bounds.room

theorem Context.pushed (ctx : Context k start a l own s)
    (mem : child.mem = s.mem.writeSize .q (l.work - 8#64) link) :
    Pushed l s child ∧ Context k start a l own child := by
  have area : below l 8 0 = ⟨l.work - 8#64,8⟩ := by
    change Region.mk (l.work - 0#64 - 8#64) 8 = _
    rw [BitVec.sub_zero]
  have space := ctx.bounds.space
  have valid := space.below_valid ctx.link_space (by decide)
  have inside := space.below_spill ctx.link_space (by decide)
  rw [area] at valid inside
  have same : Pushed l s child := by
    constructor
    intro p away
    rw [mem,byteView_write64]
    apply write64_cells_outside
    exact caller_outside_delta _ valid p (fun hit => away (inside p hit))
  exact ⟨same,ctx.advance (fun p no => same.same p
    (fun h => no (.inr (.inr (space.toGeometry.spill_inside space.toExtents p h)))))⟩

theorem Context.target (ctx : Context k start a l own s) (op : BlsMiller.Op)
    (choice : op = .add → k = false) : X86.canonical (anchor k start op).rip = true := by
  have first (i : Image k) (pos : 0 < byteLength (i.bytes start)) :
      X86.canonical (i.addr start) = true := by
    simpa only [show BitVec.ofNat 64 0 = 0#64 from rfl, BitVec.add_zero] using
      ((ctx.codeRights i).code 0 pos).1
  cases op with
  | neg => exact first (.neg .wrapper) (by exact Nat.zero_lt_succ _)
  | add =>
    apply first (.piece (.addition (choice rfl)) .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  | sub =>
    apply first (.piece .subtract .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  | square =>
    apply first (.piece .square .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  | mul =>
    apply first (.piece .multiply .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  | scaleX =>
    apply first (.piece .scale .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _
  | scaleY =>
    rw [scale_anchor]
    apply first (.piece .scale .wrapper)
    cases ‹FeatureProfile› with | mk fast => cases fast <;> exact Nat.zero_lt_succ _

def branchEvent (s : Cpu) (i : Instr) : Event :=
  (s.rip,i,[⟨true,s.regs.get .rsp-8#64,8⟩])

theorem Context.branch (ctx : Context k start a l own s)
    {curr : Cpu} {es : List Event} {disp : Val}
    (front : LinkedReplay (wrapper k start.rip) a s es curr)
    (atSite : curr.rip = start.rip + BitVec.ofNat 64 site)
    (stack : curr.regs.get .rsp = l.work) (live : curr.ms = none)
    (fits : site + 5 ≤ byteLength (stream k)) (bound : site < 2^64)
    (decoded : decodeAt (decoder k) (stream k) site = some ⟨.call (.rel disp),5⟩)
    (run : step ⟨.call (.rel disp),5⟩ curr = child) :
    Path k start a s (es ++ [branchEvent curr ⟨.call (.rel disp),5⟩]) child := by
  let i : Instr := ⟨.call (.rel disp),5⟩
  have rights : CodeAuthority (stream k) start.rip a := ctx.codeRights (.piece .main ())
  have auth : PermittedAccesses a curr i (branchEvent curr i).2.2 := by
    constructor
    · intro p hit
      obtain ⟨j,w,rfl⟩ := hit
      rw [atSite,BitVec.add_assoc,← BitVec.ofNat_add]
      exact rights.code _ (by change j < 5 at w; omega)
    · intro access mem p hit
      obtain rfl := List.mem_singleton.mp mem
      obtain ⟨j,w,rfl⟩ := hit
      change j < 8 at w
      change X86.canonical (curr.regs.get .rsp - 8#64 + _) = true ∧ a.writable _
      rw [stack]
      have grant := (ctx.memory.below ctx.link_space (by decide)).2
      have v := ctx.bounds.space.below_valid ctx.link_space (by decide)
      have area : below l 8 0 = ⟨l.work - 8#64,8⟩ := by
        change Region.mk (l.work - 0#64 - 8#64) 8 = _
        rw [BitVec.sub_zero]
      rw [area] at v grant
      exact grant _ (caller_region_contains_offset _ v j w)
  have mapped := front.keeps_code rights (ctx.code (.piece .main ()))
  have fetched := fetch_loaded mapped atSite bound decoded
  have action : LinkedReplay (wrapper k start.rip) a curr [branchEvent curr i] child := by
    rw [← run]
    exact LinkedReplay.step (family := wrapper k start.rip) (r := ()) live fetched
      (.call _) rfl auth (.nil _)
  rw [← List.append_nil (es ++ _)]
  exact Path.piece .main (front.append action) (.nil _)

#print axioms Pushed.slot
#print axioms Pushed.scalar
#print axioms Pushed.inputs
#print axioms Pushed.effect
#print axioms Context.link_space
#print axioms Context.pushed
#print axioms Context.target
#print axioms Context.branch

end Crypto.BlsMiller.X86_64
