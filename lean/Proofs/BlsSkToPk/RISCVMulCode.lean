import Proofs.BlsSkToPk.RISCVMulPreserve

namespace Crypto.BlsSkToPk.RISCV64
open Crypto.RISCV64 (CPU Addr)
open Crypto.RISCV64.Linked (Loaded Replay)
open Crypto.BlsG1Mul.Standard.RISCV64 (ImageGrants images_public entryLiteral EntryLiteral
  EntryChildCode activeStack doubleAnchor addAnchor double_placement add_placement savedArea)
open Crypto.ARM64.Imported (caller_region_contains_offset)

set_option maxRecDepth 18000
set_option maxHeartbeats 4600000

def anchor (s : CPU) := {mulAnchor s with regs := ((mulAnchor s).put 2#5 (layoutAt s).low).regs}
def dbl (s : CPU) := doubleAnchor s (BlsG1Mul.Standard.RISCV64.prepared s)
def add (s : CPU) := addAnchor s (BlsG1Mul.Standard.RISCV64.prepared s)

structure MulPools (s : CPU) : Prop where
  child : EntryChildCode (anchor s)
  literal : EntryLiteral (anchor s)
  infinity : (layoutAt s).area.Disjoint (entryLiteral (anchor s))
  doubleAway : ∀ op, (layoutAt s).area.Disjoint
    (BlsG1Double.Standard.RISCV64.poolRegion (dbl (anchor s)) op)
  addAway : ∀ op, (layoutAt s).area.Disjoint (BlsG1Add.Standard.RISCV64.poolRegion (add (anchor s)) op)
  oneAway : (layoutAt s).area.Disjoint (BlsG1Add.Standard.RISCV64.oneRegion (add (anchor s)))

theorem anchor_mem (s : CPU) : (anchor s).mem = s.mem := by cases s; rfl

variable {s t : CPU}

theorem AtMul.anchors (h : AtMul s t) :
    t.pc = (anchor s).pc ∧ t.reg 2#5 = (anchor s).reg 2#5 ∧
    activeStack (dbl t) = activeStack (dbl (anchor s)) ∧ activeStack (add t) = activeStack (add (anchor s)) := by
  have sp : t.reg 2#5 = (anchor s).reg 2#5 := by
    rw [h.stack];simp (config := {decide := true}) [anchor,CPU.reg,CPU.put]
  refine ⟨h.pc,sp,?_,?_⟩
  all_goals
    have eq : t.regs[2] = (anchor s).regs[2] := sp
    simp (config := {decide := true}) [activeStack,dbl,add,addAnchor,doubleAnchor,
      Crypto.BlsG1Mul.Standard.RISCV64.prepared,CPU.put,CPU.reg,eq]

theorem AtMul.images {e} (h : AtMul s t) (p : Replay (imagesAt s) s e t)
    (load : Loaded (imagesAt s) s.mem) (g : ImageGrants (anchor s) s) :
    Loaded (BlsG1Mul.Standard.RISCV64.imagesAt t) t.mem ∧ ImageGrants t t := by
  have l := p.keeps_code load
  have eq := images_public t (mulAnchor s) h.pc
  refine ⟨?_,?_⟩
  · rw [eq]
    exact ⟨fun i => l.bytes (.multiply i),fun i => l.readOnly (.multiply i)⟩
  · have same := images_public t (anchor s) h.anchors.1
    constructor
    · intro i
      rw [same]
      simpa only [Arm64.Memory.canExec,Crypto.HMACSHA256.RISCV64.allPerm_eq_of_perm p.keeps_permissions]
        using g.executable i
    · intro i
      rw [same]
      exact g.even i

theorem AtMul.infinity {e} (h : AtMul s t) (p : Replay (imagesAt s) s e t)
    (good : (layoutAt s).Good) (data : MulPools s) : EntryLiteral t := by
  have eq : entryLiteral t = entryLiteral (anchor s) := by rw [entryLiteral,entryLiteral,h.anchors.1]
  have c := data.literal
  refine ⟨?_,?_,?_,?_⟩
  · rw [eq]
    refine ⟨c.readable.valid,?_⟩
    intro a x
    apply keep_read p
    have granted := c.readable.read a x
    rw [anchor_mem] at granted
    exact granted
  · rw [eq];exact c.aligned
  · rw [eq,h.stack_eq]
    exact fun a x => data.infinity a ⟨good.inside 0 2048 (by change _ ≤ 2480;decide) a x.1,x.2⟩
  · rw [eq]
    intro i
    have x := caller_region_contains_offset _ c.readable.valid i.val i.isLt
    have same := h.outside good _ (fun y => data.infinity _ ⟨y,x⟩)
    have old := c.loaded i

    rw [anchor_mem] at old
    rw [Arm64.Memory.read8,same]
    exact old

end Crypto.BlsSkToPk.RISCV64
