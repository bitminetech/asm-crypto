import Proofs.BlsG2Add.X86FillGrants

set_option autoImplicit false
set_option maxRecDepth 21000
set_option maxHeartbeats 6800000

namespace Crypto.BlsG2Add.X86_64

variable [Crypto.BlsG2Double.X86_64.FeatureProfile]

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView byteView_read64)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.BlsG2Double (pointRegion pointValue)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside)
open Crypto.ARM64.Imported (caller_region_contains_offset caller_outside_delta)
open Crypto.HMACSHA256.ARM64 (writeWords_outside)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)

theorem generic_slice (s : Cpu) : pointRegion (genericBase (layout s)) = slice (stackRegion s) 2112 288 := by
  change Region.mk (s.regs.get .rsp-1112#64+768#64) 288 = Region.mk (s.regs.get .rsp-2456#64+2112#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

theorem double_slice (s : Cpu) : pointRegion (layout s).work = slice (stackRegion s) 1344 288 := by
  change Region.mk (s.regs.get .rsp-1112#64) 288 = Region.mk (s.regs.get .rsp-2456#64+1344#64) 288
  apply congrArg (fun p => Region.mk p 288)
  bv_omega

structure SelectionPorts (c : Cpu) (s : Cpu) : Prop where
  first : s.regs.get .rbx = (layout c).first
  second : s.regs.get .rbp = (layout c).second
  output : s.regs.get .r12 = (layout c).destination
  work : s.regs.get .rsp = (layout c).work
  infinity : s.regs.get .r13 = infinityAddress c

theorem selector_resources {base : Val} (c : Invocation base) {s t : Cpu}
    (before : AtWrapper c s 1474) (facts : FillFacts c s) (out : t = preparedSelection s) :
    SelectionPorts c.cpu t ∧ SelectorReady t ∧
      (∀ r off, (r,off) ∈ selectorReadBases → ∀ i : Fin 36, CanReadQ c.authority (t.regs.get r+off+BitVec.ofNat 64 (8 * i.val))) ∧
      (∀ i : Fin 36, CanWriteQ c.authority (t.regs.get .r12+BitVec.ofNat 64 (8 * i.val))) := by
  subst t
  let out := preparedSelection s
  have ports : SelectionPorts c.cpu out := ⟨
    (facts.held _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.ready.pointers.first,
    (facts.held _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.ready.pointers.second,
    (facts.held _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.ready.pointers.destination,
    (facts.held _ (by decide) (by decide) (by decide) (by decide) (by decide)).trans before.ready.pointers.workspace,
    facts.infinity⟩
  have pc : canonical out.rip = true := by
    rw [show out.rip = _ from facts.pc]
    have fetch := ((c.codeRights .wrapper).code 1784 (by cases ‹Crypto.BlsG2Double.X86_64.FeatureProfile› with | mk fast => cases fast <;> decide +kernel)).1
    simpa only [Image.addr,c.pc] using fetch
  have stackArea (r : Region) (inside : ∀ p, r.Contains p → (stackRegion c.cpu).Contains p) :
      CanRead r c.authority := fun p hit => c.readStack p (inside p hit)
  have permission (r : GPR) (off : Val) (member : (r,off) ∈ selectorReadBases) :
      let area := pointRegion (out.regs.get r+off)
      area.Valid ∧ CanRead area c.authority ∧
        (out.regs.get .r12 = out.regs.get r+off ∨ (pointRegion (out.regs.get .r12)).Disjoint area) := by
    have withinStack (r : Region) (v : r.Valid) (inside : ∀ p, r.Contains p → (stackRegion c.cpu).Contains p) :
        r.Valid ∧ CanRead r c.authority ∧ (pointRegion (out.regs.get .r12)).Disjoint r :=
      ⟨v,stackArea r inside,fun p hit => c.stackOutput p ⟨inside p hit.2,ports.output ▸ hit.1⟩⟩
    simp only [selectorReadBases,List.mem_cons,List.mem_nil_iff,or_false,Prod.mk.injEq] at member
    rcases member with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · simp only [ports.infinity,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      obtain ⟨v,r,a⟩ := withinStack _ (infinity_valid c) (infinity_inside c)
      exact ⟨v,r,.inr a⟩
    · simp only [ports.work,show (0 : Val) = 0#64 from rfl,BitVec.add_zero,double_slice]
      obtain ⟨v,r,a⟩ := withinStack (slice (stackRegion c.cpu) 1344 288)
        (slice_valid _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide))
        (slice_inside _ _ _ c.stackValid (by change 1632 ≤ 2456; decide) (by decide))
      exact ⟨v,r,.inr a⟩
    · simp only [ports.work,show (layout c.cpu).work+(768 : Val) = genericBase (layout c.cpu) from rfl,generic_slice]
      obtain ⟨v,r,a⟩ := withinStack (slice (stackRegion c.cpu) 2112 288)
        (slice_valid _ _ _ c.stackValid (by change 2400 ≤ 2456; decide) (by decide))
        (slice_inside _ _ _ c.stackValid (by change 2400 ≤ 2456; decide) (by decide))
      exact ⟨v,r,.inr a⟩
    · simp only [ports.first,ports.output,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      exact ⟨c.sourceValid false,c.readSource false,Or.inr (c.disjoint false)⟩
    · simp only [ports.second,ports.output,show (0 : Val) = 0#64 from rfl,BitVec.add_zero]
      exact ⟨c.sourceValid true,c.readSource true,Or.inr (c.disjoint true)⟩
  have ready : SelectorReady out := ⟨facts.index,facts.live,pc,ports.output.symm ▸ c.outputValid,
    fun r off hit => (permission r off hit).1,fun r off hit => (permission r off hit).2.2⟩
  refine ⟨ports,ready,?_,?_⟩
  · intro r off hit i p lane
    obtain ⟨j,byte,rfl⟩ := lane
    change j < 8 at byte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact (permission r off hit).2.1 _ (caller_region_contains_offset _ (permission r off hit).1 _ (by
      change _ < 288; have := i.isLt; omega))
  · intro i p lane
    obtain ⟨j,byte,rfl⟩ := lane
    change j < 8 at byte
    rw [ports.output,BitVec.add_assoc,← BitVec.ofNat_add]
    exact c.writeOutput _ (caller_region_contains_offset _ c.outputValid _ (by change _ < 288; have := i.isLt; omega))

structure Selected {base : Val} (c : Invocation base) (s out : Cpu) (p q x y : Bool) : Prop where
  pc : out.rip = base+1863#64
  stack : out.regs.get .rsp = (layout c.cpu).work
  live : out.ms = none
  placed : Placed c.cpu out
  value : pointValue (byteView out.mem) (layout c.cpu).destination =
    select p q x y (pointValue (byteView (preparedSelection s).mem) (layout c.cpu).first)
      (pointValue (byteView (preparedSelection s).mem) (layout c.cpu).second)
      (pointValue (byteView (preparedSelection s).mem) (layout c.cpu).work)
      (pointValue (byteView (preparedSelection s).mem) (genericBase (layout c.cpu)))
  outside : ∀ p, ¬(pointRegion (layout c.cpu).destination).Contains p →
    (byteView out.mem).cells p = (byteView (preparedSelection s).mem).cells p

theorem select_native {base : Val} (c : Invocation base) {s : Cpu} (before : AtWrapper c s 1474)
    (facts : FillFacts c s) (placed : Placed c.cpu (preparedSelection s))
    (one : (readWords (byteView s.mem) (oneRegion base).base).value = 2^384%modulus)
    (p q x y : Bool) (pMask : s.regs.get .r10 = mask p) (qMask : s.regs.get .r11 = mask q)
    (xMask : s.regs.get .r14 = mask x) (yMask : s.regs.get .r15 = mask y) :
    LinkedReplay (family base) c.authority (preparedSelection s) (selectEvents (preparedSelection s) 36)
      (selectionCPU 36 (preparedSelection s)) ∧ Selected c s (selectionCPU 36 (preparedSelection s)) p q x y := by
  let t := preparedSelection s
  let out := selectionCPU 36 t
  obtain ⟨ports,ready,read,write⟩ := selector_resources c before facts (rfl : t = preparedSelection s)
  have run := select_path c ready facts.pc placed read write 36 (by decide)
  have done := selector_loop t ready 36 (by decide)
  have keepOrigin := placed.after (by rw [c.pc]; exact run) c.codeRights
  have infinityValue : pointValue (byteView t.mem) (infinityAddress c.cpu) = infinity := by
    rw [show byteView t.mem = _ from facts.memory]
    exact filled_point _ _ _ _ one
  have g : t.regs.get .r14 = mask (!x) := by
    rw [show t.regs.get .r14 = _ from facts.inverted,xMask]
    cases x <;> decide
  have keep (r : GPR) (a : r ≠ .rax) (b : r ≠ .rcx) (d : r ≠ .rdx) (e : r ≠ .r13) (f : r ≠ .r14) :
      t.regs.get r = s.regs.get r := facts.held r a b d e f
  refine ⟨run,⟨?_,(done.kept .rsp (by decide) (by decide) (by decide)).trans ports.work,done.live,keepOrigin,?_,?_⟩⟩
  · change out.rip = _
    rw [show out.rip = _ from done.pc,if_pos rfl,show t.rip = _ from facts.pc,BitVec.add_assoc]
    rfl
  · apply output_selected (inf := infinityAddress c.cpu) infinityValue
    intro i
    have words := selector_output_word t ready i
    rw [ports.output] at words
    change wordAt (byteView out.mem) (layout c.cpu).destination i.val = _
    rw [words]
    unfold selectorWord sourceWord wordAt selectedWord chooseWord mixed
    rw [ports.first,ports.second,ports.work,ports.infinity,g,
      keep .r10 (by decide) (by decide) (by decide) (by decide) (by decide),
      keep .r11 (by decide) (by decide) (by decide) (by decide) (by decide),
      keep .r15 (by decide) (by decide) (by decide) (by decide) (by decide),pMask,qMask,yMask]
    simp only [show (0 : Val) = 0#64 from rfl,BitVec.add_zero,byteView_read64,genericBase]
    rfl
  · intro p away
    change (byteView out.mem).cells p = _
    rw [show byteView out.mem = _ from done.memory,ports.output]
    exact writeWords_outside _ _ _ _ _ (caller_outside_delta _ c.outputValid p away)

end Crypto.BlsG2Add.X86_64
