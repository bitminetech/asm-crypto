import Proofs.BlsSimpleSwu.X86Geometry

set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency true
namespace Crypto.BlsSimpleSwu.X86_64

open X86 Crypto.Baseline
open Crypto.X86_64 (Event byteView)
open Crypto.X86_64.Linked (LinkedReplay)
open Crypto.X86_64.FieldReplay (loaded)
open Crypto.BlsG1Neg.X86_64 (CodeAuthority)
open Crypto.ChaCha20.X86_64 (execute)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.HMACSHA256 (regionSlice regionSlice_valid regionSlice_inside regionSlices_disjoint)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

def parameter (s : Cpu) := read (layout s) (byteView s.mem) .input

structure SamePublic (a b : Cpu) : Prop where
  pc : a.rip = b.rip
  stack : a.regs.get .rsp = b.regs.get .rsp
  inputAddress : a.regs.get .rsi = b.regs.get .rsi
  outputAddress : a.regs.get .rdi = b.regs.get .rdi
  link : a.mem.readSize .q (a.regs.get .rsp) = b.mem.readSize .q (b.regs.get .rsp)
  value : parameter a = parameter b

theorem SamePublic.work (h : SamePublic a b) : workingStack a = workingStack b := by
  rw [workingStack, workingStack, h.stack]

theorem SamePublic.layout_eq (h : SamePublic a b) : layout a = layout b := by
  simp only [layout, frame, h.pc, h.stack, h.inputAddress, h.work]

def source (base : Val) (site : CallSite) (s : Cpu) : Cpu :=
  { s with
    rip := base + BitVec.ofNat 64 site.start
    regs := (((s.regs.set .rsp (workingStack s)).set .rbx (output s).base).set .rbp
      (layout s).input).set .r12 (layout s).table }

def slots (fast : Bool) (base : Val) (site : CallSite) (a : Cpu) : Cpu :=
  let src := source base site a
  { a with
    rip := site.target fast base
    regs := (((a.regs.set .rsp (workingStack a - 8#64)).set .rdi (site.first src)).set .rsi
      (site.second src)).set .rdx (site.third fast src) }

structure AtChild (fast : Bool) (base : Val) (site : CallSite) (a s t : Cpu) : Prop where
  before : Cursor base a s site.start
  step : Entered fast base site s t

theorem AtChild.stack (h : AtChild fast base site a s t) : t.regs.get .rsp = workingStack a - 8#64 := by
  rw [h.step.stack,h.before.stack]

theorem AtChild.first (h : AtChild fast base site a s t) :
    t.regs.get .rdi = site.first (source base site a) := by
  rw [h.step.first]
  cases site <;> simp (config := {decide := true}) [CallSite.first, source, Regs.get_set_ne,
    h.before.inputPointer, h.before.table, h.before.stack]

theorem AtChild.second (h : AtChild fast base site a s t) :
    t.regs.get .rsi = site.second (source base site a) := by
  rw [h.step.second]
  cases site <;> simp (config := {decide := true}) [CallSite.second, source, Regs.get_set_ne,
    h.before.outputPointer, h.before.table, h.before.stack]

theorem AtChild.third (h : AtChild fast base site a s t)
    (active : site ∈ [.scale,.denom,.timesA,.exceptionX,.ratio,.plusOne,.normalX,.secondX]) :
    t.regs.get .rdx = site.third fast (source base site a) := by
  rw [h.step.third]
  cases site <;> simp (config := {decide := true}) [CallSite.third, source, Regs.get_set_ne,
    h.before.pc, h.before.stack] at active ⊢

theorem AtChild.outside (h : AtChild fast base site a s t) (g : Geometry a)
    (p : Val) (away : ¬(layout a).child.Contains p) : t.mem.read p = s.mem.read p := by
  refine Crypto.ARM64.Imported.read8_of_cell (m := byteView t.mem) (before := byteView s.mem) p ?_
  rw [h.step.memory, Crypto.X86_64.byteView_write64, h.before.stack]
  exact Crypto.ARM64.Imported.write64_cells_outside _ _ _ _ (g.link_away away)

theorem AtChild.read (h : AtChild fast base site a s t) (g : Geometry a) (op : Operand) :
    readFp2 (byteView t.mem) (op.addr (layout a)) = readFp2 (byteView s.mem) (op.addr (layout a)) := by
  have valid := Operand.valid g.layout_valid op
  rw [Operand.area] at valid
  apply BlsFp6Neg.fp2_bytes_agree _ _ valid
  intro p hit
  rw [← Operand.area] at hit
  simp only [byteView, Arm64.Memory.ofFn, h.outside g p (fun e => Operand.apart g.layout_valid op p ⟨e,hit⟩)]

#print axioms SamePublic.work
#print axioms SamePublic.layout_eq
#print axioms AtChild.stack
#print axioms AtChild.first
#print axioms AtChild.second
#print axioms AtChild.third
#print axioms AtChild.outside
#print axioms AtChild.read

end Crypto.BlsSimpleSwu.X86_64
