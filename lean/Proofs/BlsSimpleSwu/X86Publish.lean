import Proofs.BlsSimpleSwu.X86ThroughSign
import Proofs.BlsSimpleSwu.X86SignReplay
import Proofs.BlsSimpleSwu.X86ReturnReplay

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
open Crypto.BlsG2Uncompress.X86_64 (Preserved)
open Crypto.BlsSimpleSwu.ARM64 (copied_first copied_second)
open Crypto.ARM64.Imported (caller_region_contains_offset)

variable {fast : Bool} {base : Val} {ra rb : Authority} {a b s t u v : Cpu}
variable {site : CallSite} {off : Nat} {ev : List Event}

structure Finishing (fast : Bool) (base : Val) extends Signing fast base where
  outputValid : (output cpu).Valid
  outputWrite : ∀ p, (output cpu).Contains p → authority.writable p
  signReads : SignReads authority (source base .denom cpu)
  successPC : X86.canonical (base + 1159#64) = true
  linkValid : (incoming cpu).Valid
  linkFrame : (incoming cpu).Disjoint (frame cpu)
  linkOutput : (incoming cpu).Disjoint (output cpu)
  returnPC : X86.canonical (cpu.mem.readSize .q (cpu.regs.get .rsp)) = true
  pops : ∀ i ≤ 6, ∀ p, Crypto.X86_64.DataByte
    ⟨false, workingStack cpu + 888#64 + BitVec.ofNat 64 (8 * i), 8⟩ p →
    X86.canonical p = true ∧ authority.readable p

def readPoint (m : Mem) (addr : Val) : Point :=
  ((readFp2 (byteView m) addr).values,(readFp2 (byteView m) (addr + 96#64)).values)

structure OutputState (base : Val) (origin current : Cpu) (off : Nat) : Prop where
  cursor : Cursor base origin current off
  saved : ∀ p, (saveArea origin).Contains p → current.mem.read p = (captured origin).mem.read p
  frame : ∀ p, ¬(frame origin).Contains p → ¬(output origin).Contains p → current.mem.read p = origin.mem.read p

theorem OutputState.preserves (c : Finishing fast base) (h : OutputState base c.cpu s off) :
    Preserved c.authority c.cpu s :=
  fun p no => h.frame p (fun hit => no (c.gate.writable p hit)) (fun hit => no (c.outputWrite p hit))

theorem OutputState.loaded (c : Finishing fast base) (h : OutputState base c.cpu s off) :
    Crypto.X86_64.FieldReplay.loaded (instructions fast) base s :=
  fun j hj => (congrArg UInt8.ofBitVec (h.preserves c _ (c.gate.code.separate _
    (c.gate.code.code j hj).2))).trans (c.gate.image j hj)

theorem saved_inside (g : Geometry a) {p : Val} (hit : (saveArea a).Contains p) : (frame a).Contains p :=
  regionSlice_inside _ 2312 48 g.valid (by change _ ≤ 2360; decide) _ hit

structure Published (base : Val) (origin current : Cpu) (x y : Value) (off : Nat) : Prop extends
    OutputState base origin current off where
  point : readPoint current.mem (output origin).base = (x,y)
  root : value origin current (.work 6) = y
  valid : BlsFp6Mul.reduced y
  value : plan (parameter origin) = picked (parameter origin) x y

def matched (origin : Cpu) (y : Value) := sign (parameter origin) == sign y
def orientOffset (ok : Bool) := if ok then 1159 else 1138

variable {x y : Value}

theorem publish (c : Finishing fast base) (h : SignedPoint base c.cpu s x y)
    (done : OutputCopied true s t) :
    Published base c.cpu t x y 1120 ∧
    t.mem.readSize .q (signArea c.cpu false).base = sign (parameter c.cpu) ∧
    t.mem.readSize .q (signArea c.cpu true).base = sign y := by
  have g := c.gate.geometry
  have src : copySource true s = workingStack c.cpu + 480#64 := congrArg (· + 480#64) h.cursor.stack
  have dst : copyTarget true s = (output c.cpu).base := h.cursor.outputPointer
  have outside (p : Val) (away : ¬(output c.cpu).Contains p) : t.mem.read p = s.mem.read p := by
    apply done.outside (copy_access c.toCopying h.cursor true)
    rw [dst]
    exact away
  have work (p : Val) (hit : (frame c.cpu).Contains p) : t.mem.read p = s.mem.read p :=
    outside p (fun m => g.outsideOutput p ⟨hit,m⟩)
  have bits (b : Bool) : t.mem.readSize .q (signArea c.cpu b).base = s.mem.readSize .q (signArea c.cpu b).base := by
    apply Mem.readN_congr
    intro j hj
    have valid : (signArea c.cpu b).Valid := regionSlice_valid _ (signOffset b) 8 g.layout_valid.work
      (by change signOffset b + 8 ≤ 880; cases b <;> decide)
    exact work _ (g.work (sign_inside g (caller_region_contains_offset _ valid j hj)))
  refine ⟨⟨⟨⟨?_, done.live, done.stack.trans h.cursor.stack, done.output.trans h.cursor.outputPointer,
    done.input.trans h.cursor.inputPointer, done.table.trans h.cursor.table⟩,
    fun p hit => (work p (saved_inside g hit)).trans (h.saved p hit),
    fun p off away => (outside p away).trans (h.frame p off)⟩,?_,?_,h.valid,h.value⟩,
    (bits false).trans h.signU,(bits true).trans h.signY⟩
  · rw [done.pc,h.cursor.pc,BitVec.add_assoc]; rfl
  · rw [readPoint,done.memory,src,dst,show words true = 24 from rfl,
      copied_first _ _ _ 24 (by decide) (by decide),copied_second,BitVec.add_assoc]
    exact Prod.ext h.xValue h.yValue
  · refine Eq.trans ?_ h.yValue
    have valid := Operand.valid g.layout_valid (.work 6)
    rw [Operand.area] at valid
    apply congrArg BlsFp2Add.Coefficients.values
    apply BlsFp6Neg.fp2_bytes_agree _ _ valid
    intro p hit
    rw [← Operand.area] at hit
    simp only [byteView, Arm64.Memory.ofFn, work p (g.work (work_inside g.layout_valid 6 hit))]

theorem compare_sign (c : Finishing fast base) (h : Published base c.cpu s x y 1120)
    (a : s.mem.readSize .q (signArea c.cpu false).base = sign (parameter c.cpu))
    (b : s.mem.readSize .q (signArea c.cpu true).base = sign y) :
    Path fast base c.authority s (signEvents (base + 1120#64) (workingStack c.cpu)) (execute signTest s) ∧
      Published base c.cpu (execute signTest s) x y (orientOffset (matched c.cpu y)) := by
  have reads : SignReads c.authority s := by
    have k := c.signReads
    simp (config := {decide := true}) only [SignReads,source,Regs.get_set_ne,Regs.get_set_same,h.cursor.stack] at k ⊢
    exact k
  obtain ⟨run,post⟩ := sign_replay fast s h.cursor.pc h.cursor.live (h.toOutputState.loaded c)
    c.gate.code reads c.successPC
  rw [h.cursor.stack] at run
  have pc : (execute signTest s).rip = base + BitVec.ofNat 64 (orientOffset (matched c.cpu y)) := by
    change s.mem.readSize .q (workingStack c.cpu + 864#64) = _ at a
    change s.mem.readSize .q (workingStack c.cpu + 872#64) = _ at b
    rw [post.pc,h.cursor.pc,h.cursor.stack,a,b,matched,orientOffset]
    simp only [beq_iff_eq]
    split <;> rw [BitVec.add_assoc] <;> rfl
  refine ⟨.wrapper run,⟨⟨pc,post.live,(post.kept _ (by decide)).trans h.cursor.stack,
    (post.kept _ (by decide)).trans h.cursor.outputPointer,(post.kept _ (by decide)).trans h.cursor.inputPointer,
    (post.kept _ (by decide)).trans h.cursor.table⟩,?_,?_⟩,?_,?_,h.valid,h.value⟩
  · rw [post.memory]; exact h.saved
  · rw [post.memory]; exact h.frame
  · rw [post.memory]; exact h.point
  · unfold value; rw [post.memory]; exact h.root

#print axioms OutputState.preserves
#print axioms OutputState.loaded
#print axioms saved_inside
#print axioms publish
#print axioms compare_sign

end Crypto.BlsSimpleSwu.X86_64
