import Proofs.BlsSimpleSwu.RISCVSignAdmission

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFp2Sgn0.RISCV64 (inputRegion outputRegion stackRegion stepBound SerialCall serial_pair)
open Crypto.BlsFp2Sgn0.RISCV64 renaming coefficient → signCoefficient

variable {base : Addr} {s t : CPU} {y : Bool}

def signResult (origin before : CPU) (y : Bool) :=
  sign (read (layout origin) before.mem (signSource y))

structure Signed (base : Addr) (origin before current : CPU) (y : Bool) : Prop extends
    LocalState base origin current ((signSite y).offset + 4) where
  bit : current.mem.read64 (signArea origin y).base = signResult origin before y
  keep : ∀ p, ¬(childArea origin 400).Contains p → ¬(signArea origin y).Contains p →
    current.mem.cells p = before.mem.cells p

theorem Signed.work (c : Invocation base) (h : Signed base c.cpu s t y) (i : Fin 9) :
    read (layout c.cpu) t.mem (.work i) = read (layout c.cpu) s.mem (.work i) := by
  have valid := Operand.valid (layout_valid c.toResources) (.work i)
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply read_pair_same valid
  intro q m
  have hit : ((Operand.work i).region (layout c.cpu)).Contains q := by rw [Operand.area]; exact m
  exact h.keep q
    (fun v => Operand.apart (layout_valid c.toResources) (.work i) q ⟨child_inside c 400 (by decide) v,hit⟩)
    (fun v => slot_bit_disjoint c i y q ⟨hit,v⟩)

private theorem sign_value_at (m : Arm64.Memory) (addr : Addr) :
    BlsFp2Sgn0.reference (readWords m addr).bytes (readWords m (addr + 48#64)).bytes =
      sign (readFp2 m addr).values := by
  unfold sign
  rw [← bytes_element]
  rfl

theorem lift_sign (c : Invocation base) (p : SignReady base c.cpu s y)
    {ev : List (List Access)} (run : SerialCall (signInvocation c p) ev t) :
    Path c.cpu (entered (signSite y) base s) ev t ∧ Signed base c.cpu s t y := by
  let e := entered (signSite y) base s
  have edge := entered_effect (signSite y) base s
  have g : SignGeometry base c.cpu e y := sign_geometry p
  have res := run.result
  have exit : ChildExit e t := ⟨res.returns,res.stack,res.saved 2,res.saved 3,res.saved 4⟩
  have path : Path c.cpu e ev t := by
    refine ⟨.sign ?_,res.fixed⟩; rw [c.pc]; exact run.run
  have keep (q : Addr) (off : ¬(childArea c.cpu 400).Contains q)
      (away : ¬(signArea c.cpu y).Contains q) : t.mem.cells q = s.mem.cells q := by
    refine (run.outside q ?_).trans (congrArg (fun m : Arm64.Memory => m.cells q) edge.memory)
    rintro (bit | spill)
    · rw [sign_entry c p,g.dst] at bit; exact away bit
    · rw [sign_entry c p,g.child] at spill; exact off spill
  have mem : e.mem = s.mem := edge.memory
  refine ⟨path,p.toLocalState.advance (c := c) (exit.cursor p.cursor) ?_ ?_ ?_,?_,keep⟩
  · intro q; rw [path.stable.perm,mem]
  · intro q n h; exact path.stable.read q n (by rw [mem]; exact h)
  · intro q away
    exact keep q (fun hit => away (nonsaved c 1152 400 (by decide) hit))
      (fun hit => away (nonsaved c _ _ (sign_bound y) hit))
  · have word := res.value
    change t.mem.read64 (outputRegion e).base =
      BlsFp2Sgn0.reference (readWords e.mem (signCoefficient e false).base).bytes
        (readWords e.mem (signCoefficient e true).base).bytes at word
    rw [g.dst,(sign_coefficients e).1,(sign_coefficients e).2,g.src,mem,sign_value_at] at word
    exact word

theorem paired_sign (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SignReady base a.cpu s y) (hb : SignReady base b.cpu t y) :
    ∃ ev sa sb, ev.length ≤ 6 + stepBound ∧
      Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Signed base a.cpu s sa y ∧ Signed base b.cpu t sb y := by
  obtain ⟨front,len,left,right⟩ := invoke_path a b (signSite y) ha.toLocalState hb.toLocalState
  have ga := sign_geometry ha
  have gb := sign_geometry hb
  have dest : (signArea a.cpu y).base = (signArea b.cpu y).base := by
    rw [signArea,signArea,scratch_base,scratch_base]
    exact congrArg (fun sp => sp - 992#64 + BitVec.ofNat 64 (signOffset y)) same.stack
  obtain ⟨ev,u,v,n,pa,pb⟩ := serial_pair (signInvocation a ha) (signInvocation b hb)
    (entered_stack (site := signSite y) same ha.cursor hb.cursor)
    ((congrArg Region.base ga.src).trans
      ((operand_same same (signSource y)).trans (congrArg Region.base gb.src).symm))
    ((congrArg Region.base ga.dst).trans (dest.trans (congrArg Region.base gb.dst).symm))
    ((entered_effect (signSite y) base s).link.trans (entered_effect (signSite y) base t).link.symm)
  obtain ⟨xa,sa⟩ := lift_sign a ha pa
  obtain ⟨xb,sb⟩ := lift_sign b hb pb
  refine ⟨_,u,v,?_,left.append xa,right.append xb,sa,sb⟩
  rw [List.length_append]
  exact Nat.add_le_add len n

#print axioms Signed.work
#print axioms lift_sign
#print axioms paired_sign

end Crypto.BlsSimpleSwu.RISCV64
