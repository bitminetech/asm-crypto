import Proofs.BlsSimpleSwu.RISCVThroughSign

set_option autoImplicit false
set_option maxRecDepth 25000
set_option maxHeartbeats 3100000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.BlsFp2Sgn0.RISCV64 (execute)
open Crypto.BlsSimpleSwu.ARM64 (copied_first copied_second)
open Crypto.BlsFp6Neg (readFp2)

variable {base : Addr} {s t : CPU} {off : Nat}

def readPoint (m : Arm64.Memory) (addr : Addr) : Point :=
  (readPair m addr,readPair m (addr + 96#64))

structure OutputState (base : Addr) (origin current : CPU) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  context : Context origin current
  saved : ∀ p, (saveArea origin).Contains p → current.mem.cells p = (execute capture origin).mem.cells p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → current.mem.cells p = origin.mem.cells p

def OutputOnly (origin s t : CPU) : Prop :=
  ∀ p, ¬(output origin).Contains p → t.mem.cells p = s.mem.cells p

theorem OutputOnly.inFrame (c : Invocation base) (h : OutputOnly c.cpu s t) :
    ∀ p, (frame c.cpu).Contains p → t.mem.cells p = s.mem.cells p :=
  fun p a => h p (fun b => c.stackOutput p ⟨a,b⟩)

theorem OutputOnly.work (c : Invocation base) (h : OutputOnly c.cpu s t) (i : Fin 9) :
    read (layout c.cpu) t.mem (.work i) = read (layout c.cpu) s.mem (.work i) := by
  have valid := Operand.valid (layout_valid c.toResources) (.work i)
  rw [Operand.area] at valid
  apply congrArg BlsFp2Add.Coefficients.values
  apply read_pair_same valid
  intro p hit
  apply h.inFrame c p
  apply slot_inside c i
  rw [Operand.area]; exact hit

theorem LocalState.outputState (h : LocalState base s t off) : OutputState base s t off :=
  ⟨h.cursor,h.context,h.saved,fun p away _ => h.frame p away⟩

theorem OutputState.advance (c : Invocation base) (h : OutputState base c.cpu s off)
    {next : Nat} (cur : Cursor base c.cpu t next) {ev : List (List Access)}
    (path : Path c.cpu s ev t)
    (keep : ∀ p, ¬(layout c.cpu).child.Contains p → ¬(output c.cpu).Contains p →
      t.mem.cells p = s.mem.cells p) :
    OutputState base c.cpu t next := by
  have outside (p : Addr) (off : ¬(Crypto.BlsSimpleSwu.RISCV64.frame c.cpu).Contains p)
      (away : ¬(output c.cpu).Contains p) :=
    keep p (fun m => off (local_inside c.toResources 0 1552 (by decide) m)) away
  refine ⟨cur,h.context.advance path.stable.perm path.stable.read ?_ c.separated,?_,
    fun p a b => (outside p a b).trans (h.frame p a b)⟩
  · exact fun p a => outside p (fun m => a (.inr m)) (fun m => a (.inl m))
  · intro p m
    exact (keep p (fun hit => local_disjoint c.toResources 0 1552 2432 104 (by decide)
      (by decide) p ⟨hit,m⟩) (fun hit => c.stackOutput p
      ⟨local_inside c.toResources 2432 104 (by decide) m,hit⟩)).trans (h.saved p m)

theorem emit_point (c : Invocation base) (h : LocalState base c.cpu s 324)
    {ev : List (List Access)} (path : Path c.cpu s ev (copied true s)) :
    OutputState base c.cpu (copied true s) 348 ∧ OutputOnly c.cpu s (copied true s) ∧
    readPoint (copied true s).mem (output c.cpu).base =
      (read (layout c.cpu) s.mem (.work 5),read (layout c.cpu) s.mem (.work 6)) := by
  have data := point_access (c := c) h
  have a := data.done
  have dst : copyTarget true s = (output c.cpu).base := h.cursor.outputPointer
  have keep : OutputOnly c.cpu s (copied true s) := by
    intro p away
    apply data.outside
    rw [dst]; exact away
  have pc : (copied true s).pc = base + BitVec.ofNat 64 348 := by
    rw [a.pc,h.cursor.pc,BitVec.add_assoc]; rfl
  refine ⟨h.outputState.advance c ⟨pc,a.stack.trans h.cursor.stack,a.output.trans h.cursor.outputPointer,
    a.input.trans h.cursor.inputPointer,a.table.trans h.cursor.table⟩ path (fun p _ => keep p),keep,?_⟩
  have src : copySource true s = workingStack c.cpu + 480#64 := congrArg (· + 480#64) h.cursor.stack
  rw [a.memory,dst,src]
  unfold readPoint readPair
  rw [copied_first _ _ _ _ (by decide) (by decide)]
  change (_, (readFp2 (BlsFp12Conjugate.copyWords _ _ _ 24) _).values) = _
  rw [copied_second,BitVec.add_assoc]
  rfl

#print axioms OutputOnly.inFrame
#print axioms OutputOnly.work
#print axioms LocalState.outputState
#print axioms OutputState.advance
#print axioms emit_point

end Crypto.BlsSimpleSwu.RISCV64
