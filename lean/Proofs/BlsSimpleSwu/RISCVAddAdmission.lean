import Proofs.BlsSimpleSwu.RISCVWrite
import Proofs.BlsFp2AddStandard.RISCVEqual

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 3800000
namespace Crypto.BlsSimpleSwu.RISCV64

open Crypto.RISCV64 (CPU Addr)
open Crypto.Baseline (Region)
open Crypto.BlsFp6Mul (reduced)
open Crypto.BlsFp2AddStandard.RISCV64 (left right destination stack constants codeRegion lane laneLow laneHigh)
open Crypto.HMACSHA256 (frame_base_end)

variable {base : Addr} {s : CPU}

structure AddReady (base : Addr) (origin current : CPU) : Prop extends
    LocalState base origin current CallSite.denom.start where
  lhs : reduced (read (layout origin) current.mem (.work 2))
  rhs : reduced (read (layout origin) current.mem (.work 1))

structure AddGeometry (origin e : CPU) : Prop where
  a : left e = (Operand.work 2).region (layout origin)
  b : right e = (Operand.work 1).region (layout origin)
  dst : destination e = (Operand.work 3).region (layout origin)
  scratch : stack e = childArea origin 32

theorem add_geometry {origin : CPU} (h : AddReady base origin s) :
    AddGeometry origin (entered .denom base s) := by
  have a := entered_effect .denom base s
  constructor
  · rw [left, a.first]
    exact congrArg (fun p => Region.mk (p + 192#64) 96) h.cursor.stack
  · rw [right, a.second]
    exact congrArg (fun p => Region.mk (p + 96#64) 96) h.cursor.stack
  · rw [destination, a.third]
    exact congrArg (fun p => Region.mk (p + 288#64) 96) h.cursor.stack
  · change Region.mk ((entered .denom base s).reg 2#5 - 32#64) 32 = _
    rw [a.stack, h.cursor.stack, ← child_base origin 32 (by decide)]
    rfl

theorem working_available (c : Invocation base) : 1552 ≤ (workingStack c.cpu).toNat := by
  have room := c.stackAvailable
  have a := frame_base_end (c.cpu.reg 2) 992 (by omega)
  change 1552 ≤ (c.cpu.reg 2 - BitVec.ofNat 64 992).toNat
  omega

def addResources (c : Invocation base) (h : AddReady base c.cpu s) :
    BlsFp2AddStandard.RISCV64.Resources (addAt base) := by
  let e := entered .denom base s
  have call := entered_effect .denom base s
  have pc : e.pc = addAt base := call.pc
  have atBase : e.pc = addAt c.cpu.pc := by rw [c.pc]; exact pc
  have ctx : Context c.cpu e := entered_context (c := c) .denom h.context
  have code (i : BlsFp2AddStandard.RISCV64.ImageId) : i.addr e = (Image.add i).address c.cpu := by
    cases i <;> simp only [BlsFp2AddStandard.RISCV64.ImageId.addr, atBase] <;> rfl
  have extent (i : BlsFp2AddStandard.RISCV64.ImageId) : codeRegion e i = codeArea c.cpu (.add i) := by
    rw [codeRegion,code]; rfl
  have table : constants e = literalArea c.cpu .addModulus := by rw [constants,atBase]; rfl
  have g : AddGeometry c.cpu e := add_geometry h
  have v := layout_valid c.toResources
  have dest (p : Addr) (hit : (destination e).Contains p) :=
    slot_inside c 3 (p := p) (g.dst ▸ hit)
  have child (p : Addr) (hit : (stack e).Contains p) :=
    child_frame c 32 (by decide) (p := p) (g.scratch ▸ hit)
  have sp : e.reg 2#5 = workingStack c.cpu := call.stack.trans h.cursor.stack
  have mem : e.mem = s.mem := call.memory
  refine {
    cpu := e
    pc := pc
    placed := ⟨?_, ?_, ?_⟩
    codeExtent := by intro i; rw [extent]; exact c.validCode _
    alignedSP := by rw [sp]; exact working_aligned c
    stackNoWrap := by rw [sp]; have := working_available c; omega
    linkAligned := by rw [call.link]; exact aligned_return c _
    alignedLeft := by rw [g.a]; exact operand_aligned c _
    alignedRight := by rw [g.b]; exact operand_aligned c _
    alignedOut := by rw [g.dst]; exact operand_aligned c _
    alignedTable := by rw [table]; exact (c.literals _).aligned
    leftReadable := by rw [g.a]; exact ⟨Operand.valid v _,operand_read c ctx _⟩
    rightReadable := by rw [g.b]; exact ⟨Operand.valid v _,operand_read c ctx _⟩
    tableReadable := by
      rw [table]
      exact ⟨(c.literals _).extent,fun p hit => ctx.read p _ (c.readLiteral _ p hit)⟩
    stackReadable := ⟨by rw [g.scratch]; exact child_valid c 32 (by decide),
      fun p hit => ctx.read p _ (c.readFrame p (child p hit))⟩
    outExtent := by rw [g.dst]; exact Operand.valid v _
    writeStack := fun p hit => ctx.write p _ (c.writeFrame p (child p hit))
    writeOut := fun p hit => ctx.write p _ (c.writeFrame p (dest p hit))
    outSepLeft := by rw [g.dst,g.a]; exact Operand.distinct v (by decide)
    outSepRight := by rw [g.dst,g.b]; exact Operand.distinct v (by decide)
    outSepCode := by intro i; rw [extent]; exact frame_code c _ dest _
    outSepTable := by rw [table]; exact frame_literal c _ dest _
    stackSepLeft := by rw [g.scratch,g.a]; exact child_apart c 32 (by decide) _
    stackSepRight := by rw [g.scratch,g.b]; exact child_apart c 32 (by decide) _
    stackSepCode := by intro i; rw [extent]; exact frame_code c _ child _
    stackSepTable := by rw [table]; exact frame_literal c _ child _
    stackSepOut := by rw [g.scratch,g.dst]; exact child_apart c 32 (by decide) _
    poolMatches := ?_
    leftCanonical := ?_
    rightCanonical := ?_
  }
  · intro i; rw [code]; exact ctx.encoded (c := c) (.add i)
  · intro i; rw [code]; exact (ctx.placed (c := c) (.add i)).executable
  · intro i; rw [code]; exact c.alignedCode (.add i)
  · rw [table]
    exact (Context.literal_words c ctx .addModulus (Nat.le_refl 48)).trans
      (c.constants.directModulus _ (by simp))
  · intro hi
    rw [g.a,mem]
    cases hi
    · rw [laneLow]; exact h.lhs.1
    · rw [laneHigh]; exact h.lhs.2
  · intro hi
    rw [g.b,mem]
    cases hi
    · rw [laneLow]; exact h.rhs.1
    · rw [laneHigh]; exact h.rhs.2

#print axioms add_geometry
#print axioms working_available

end Crypto.BlsSimpleSwu.RISCV64
