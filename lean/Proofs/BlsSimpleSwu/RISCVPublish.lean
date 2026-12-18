import Proofs.BlsSimpleSwu.RISCVEmit

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 2700000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.ARM64.Imported (caller_region_contains_offset)
open Crypto.HMACSHA256.ARM64 (read64_eq_of_cells)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.Poly1305.RISCV64 (PublicFlow)

variable {base : Addr} {s t : CPU} {x y : Value}

structure Published (base : Addr) (origin current : CPU) (x y : Value) (off : Nat) : Prop extends
    OutputState base origin current off where
  point : readPoint current.mem (output origin).base = (x,y)
  root : read (layout origin) current.mem (.work 6) = y
  valid : BlsFp6Mul.reduced y
  value : plan (parameter origin) = picked (parameter origin) x y

def matched (origin : CPU) (y : Value) := sign (parameter origin) == sign y

theorem preserve_sign (c : Invocation base) (h : OutputOnly c.cpu s t) (b : Bool) :
    t.mem.read64 (signArea c.cpu b).base = s.mem.read64 (signArea c.cpu b).base := by
  apply read64_eq_of_cells
  intro i
  apply h.inFrame c
  exact local_inside c.toResources _ _ ((sign_bound b).trans (by decide))
    (caller_region_contains_offset _ (sign_valid c b) i.val i.isLt)

def orientOffset (ok : Bool) := if ok then 370 else 360

theorem publish (c : Invocation base) (h : SignedPoint base c.cpu s x y)
    {ev : List (List Access)} (path : Path c.cpu s ev (copied true s)) :
    Published base c.cpu (copied true s) x y 348 ∧
    (copied true s).mem.read64 (signArea c.cpu false).base = sign (parameter c.cpu) ∧
    (copied true s).mem.read64 (signArea c.cpu true).base = sign y := by
  obtain ⟨post,keep,point⟩ := emit_point c h.toLocalState path
  rw [h.xValue,h.yValue] at point
  exact ⟨⟨post,point,(keep.work c 6).trans h.yValue,h.valid,h.value⟩,
    (preserve_sign c keep false).trans h.signU,(preserve_sign c keep true).trans h.signY⟩

theorem compare_point (c : Invocation base) (h : Published base c.cpu s x y 348)
    (lo : s.mem.read64 (signArea c.cpu false).base = sign (parameter c.cpu))
    (hi : s.mem.read64 (signArea c.cpu true).base = sign y)
    {ev : List (List Access)} (path : Path c.cpu s ev (execute signTest s)) :
    Published base c.cpu (execute signTest s) x y (orientOffset (matched c.cpu y)) := by
  have a := route_sign s
  have pc : (execute signTest s).pc = base + BitVec.ofNat 64 (orientOffset (matched c.cpu y)) := by
    rw [signArea,scratch_base] at lo hi
    change s.mem.read64 (workingStack c.cpu + 864#64) = _ at lo
    change s.mem.read64 (workingStack c.cpu + 872#64) = _ at hi
    rw [a.pc,h.cursor.pc,h.cursor.stack,lo,hi,BitVec.add_assoc,matched]
    by_cases eq : sign (parameter c.cpu) = sign y
    · rw [if_pos eq,eq,beq_self_eq_true]; rfl
    · rw [if_neg eq,show (sign (parameter c.cpu) == sign y) = false from by simp [eq]]; rfl
  refine ⟨h.toOutputState.advance c ⟨pc,a.stack.trans h.cursor.stack,a.output.trans h.cursor.outputPointer,
    a.input.trans h.cursor.inputPointer,a.table.trans h.cursor.table⟩ path ?_,?_,?_,h.valid,h.value⟩
  · intro p _ _; rw [a.memory]
  · rw [a.memory]; exact h.point
  · rw [a.memory]; exact h.root

theorem paired_publish (a b : Invocation base) (same : SamePublic a.cpu b.cpu)
    (ha : SignedPoint base a.cpu s x y) (hb : SignedPoint base b.cpu t x y) :
    ∃ ev sa sb, ev.length = 150 ∧ Path a.cpu s ev sa ∧ Path b.cpu t ev sb ∧
      Published base a.cpu sa x y (orientOffset (matched a.cpu y)) ∧
      Published base b.cpu sb x y (orientOffset (matched b.cpu y)) := by
  have work : workingStack a.cpu = workingStack b.cpu := congrArg (· - 992#64) same.stack
  have stack := ha.cursor.stack.trans (work.trans hb.cursor.stack.symm)
  have dst := ha.cursor.outputPointer.trans (same.outputAddress.trans hb.cursor.outputPointer.symm)
  obtain ⟨ev,n,pa,pb⟩ := copy_paired true s t ha.cursor.pc hb.cursor.pc
    (ha.context.wrapper (c := a)) (hb.context.wrapper (c := b))
    (ha.context.executable (c := a)) (hb.context.executable (c := b)) stack dst
    (point_access (c := a) ha.toLocalState) (point_access (c := b) hb.toLocalState)
  obtain ⟨wa,la,ua⟩ := publish a ha (wrapper_path a pa ha.context)
  obtain ⟨wb,lb,ub⟩ := publish b hb (wrapper_path b pb hb.context)
  have pub : PublicFlow [0#5,2#5] (copied true s) (copied true t) := by
    refine ⟨wa.cursor.pc.trans wb.cursor.pc.symm,?_⟩
    intro r member
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
    · exact (Crypto.RISCV64.reg_zero _).trans (Crypto.RISCV64.reg_zero _).symm
    · exact wa.cursor.stack.trans (work.trans wb.cursor.stack.symm)
  obtain ⟨tail,m,qa,qb⟩ := sign_paired _ _ wa.cursor.pc wb.cursor.pc pub
    (wa.context.wrapper (c := a)) (wb.context.wrapper (c := b))
    (wa.context.executable (c := a)) (wb.context.executable (c := b))
    (sign_reads (c := a) wa.context wa.cursor.stack) (sign_reads (c := b) wb.context wb.cursor.stack)
  refine ⟨_,_,_,?_,(wrapper_path a pa ha.context).append (wrapper_path a qa wa.context),(wrapper_path b pb hb.context).append (wrapper_path b qb wb.context),
    compare_point a wa la ua (wrapper_path a qa wa.context),compare_point b wb lb ub (wrapper_path b qb wb.context)⟩
  rw [List.length_append,n,m]; rfl

#print axioms preserve_sign
#print axioms publish
#print axioms compare_point
#print axioms paired_publish

end Crypto.BlsSimpleSwu.RISCV64
