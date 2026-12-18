import Proofs.BlsG2Decode.RISCVSubgroupLayout
import Proofs.BlsG2Uncompress.RISCVInvocation
import Proofs.BlsG2Decode.RISCVRetirement

set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 5000000

namespace Crypto.BlsG2Decode.RISCV64

open Crypto.Baseline (BorrowScope CallAccess)
open Crypto.RISCV64 (CPU Addr Access MemorySchedule memoryEvent BorrowAgreement)
open Crypto.RISCV64.SailPort
variable {P Q : Addr → Prop} {env : MemorySchedule P} {tick : Nat}
  {m n k : Machine} {s t u : CPU} {e f : List (List Access)}

open Crypto.Baseline (Region)
open Crypto.BlsG2Decode.Image (riscvInstructions)
open Crypto.BlsG2Uncompress.RISCV64 (callerStack)
open Crypto.BlsG2InSubgroup.RISCV64 (codeBytes target subgroupStatic subgroupPools slot)
open Crypto.BlsClearCofactor.RISCV64 (Included)
open Crypto.Keccak256 (CodeLoaded byteLength)
open Crypto.ARM64.Imported (caller_region_contains_offset)

def wrapperArea (base : Addr) : Region := ⟨base, byteLength riscvInstructions + 2⟩

def parserStatic (base p : Addr) : Prop :=
  let addr := parserBase base
  (BlsG2Uncompress.RISCV64.wrapperArea addr).Contains p ∨
    (BlsG2Uncompress.RISCV64.oneRegion addr).Contains p ∨
    (BlsG2Uncompress.RISCV64.twistArea addr).Contains p ∨
    BlsG2Uncompress.RISCV64.parserShared addr p ∨
    (∃ u, BlsG2Uncompress.RISCV64.arithmeticShared addr u p) ∨
    BlsG2Uncompress.RISCV64.rootShared addr p ∨ BlsG2Uncompress.RISCV64.signShared addr p

def predicateStatic (base p : Addr) : Prop :=
  (∃ u : CPU, u.pc = subgroupBase base ∧ codeBytes u p) ∨
    ∃ k, ∃ t : CPU, t.pc = target (subgroupBase base) k ∧
      (subgroupStatic t.pc t p k ∨ subgroupPools t.pc t p k)

def scopeAt (base : Addr) (s : CPU) : BorrowScope where
  shared p := (wrapperArea base).Contains p ∨ parserStatic base p ∨
    predicateStatic base p ∨ (callerInput s).Contains p
  exclusive p := (fullStack s).Contains p ∨ (callerOutput s).Contains p

structure Resources (base : Addr) (s : CPU) : Prop where
  memory : CallerMemory s
  wrapper : CodeLoaded (fun p => UInt8.ofBitVec (s.mem.read8 p)) base riscvInstructions
  placement : ChunkCodePlacement riscvInstructions base s.mem
  aligned : base.toNat % 8 = 0
  separated : ∀ p, (scopeAt base s).exclusive p → (scopeAt base s).shared p → False
  ram : ∀ p, (scopeAt base s).protected p → RAMWindow p 1
  link : (s.reg 1#5).toNat % 2 = 0

variable {base : Addr}

structure ParserPosition (s t : CPU) : Prop where
  stack : t.reg 2 = s.reg 2 - 416#64
  input : t.reg 10#5 = s.reg 10#5
  scratch : t.reg 11#5 = (pointSlot s).base

theorem ParserPosition.frame (h : ParserPosition s t) :
    callerStack t = Core.riscv.slot (s.reg 2) .parser := by
  change Region.mk (t.reg 2 - 1936#64) 1936 = _
  rw [h.stack]
  have addr := Core.riscv.parser_base (s.reg 2)
  simp only [Core.childSP, Core.incoming, BitVec.sub_zero] at addr
  exact congrArg (fun p => Region.mk p 1936) addr.symm

theorem ParserPosition.point (h : ParserPosition s t) : callerOutput t = pointSlot s := by
  unfold callerOutput
  rw [h.scratch]
  rfl

theorem parser_shared (h : ParserPosition s t) (p : Addr)
    (seen : (BlsG2Uncompress.RISCV64.scope (parserBase base) t).shared p) :
    (scopeAt base s).shared p := by
  rcases seen with input | wrapper | one | twist | parse | arith | root | sign
  · change (callerInput t).Contains p at input
    exact .inr (.inr (.inr (by simpa only [callerInput, h.input] using input)))
  · exact .inr (.inl (.inl wrapper))
  · exact .inr (.inl (.inr (.inl one)))
  · exact .inr (.inl (.inr (.inr (.inl twist))))
  · exact .inr (.inl (.inr (.inr (.inr (.inl parse)))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inl ⟨t, arith⟩))))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inl root)))))))
  · exact .inr (.inl (.inr (.inr (.inr (.inr (.inr (.inr sign)))))))

theorem parser_region (h : ParserPosition s t) (valid : (fullStack s).Valid) (p : Addr)
    (seen : (BlsG2Uncompress.RISCV64.scope (parserBase base) t).exclusive p) :
    (fullStack s).Contains p := by
  rcases seen with stack | point
  · exact Core.riscv.inside _ valid .parser p (h.frame ▸ stack)
  · change (callerOutput t).Contains p at point
    rw [h.point] at point
    exact Core.riscv.inside _ valid .point p point

theorem parser_included (h : ParserPosition s t) (valid : (fullStack s).Valid) :
    Included (BlsG2Uncompress.RISCV64.scope (parserBase base) t) (scopeAt base s) :=
  ⟨fun p hit => hit.elim (fun a => .inl (parser_shared h p a))
    (fun a => .inr (.inl (parser_region h valid p a))),
    fun p a => .inl (parser_region h valid p a)⟩

theorem predicate_region (h : Placed s t) (valid : (fullStack s).Valid) (p : Addr)
    (seen : (BlsG2InSubgroup.RISCV64.scopeAt t).exclusive p) : (fullStack s).Contains p := by
  rcases seen with work | flag
  · exact Core.riscv.inside _ valid .predicate p
      (subgroup_stack h ▸ (show (predicateStack t).Contains p from work))
  · rw [subgroup_flag h] at flag
    exact Core.riscv.inside _ valid .flag p flag

theorem predicate_included (h : Placed s t) (pc : t.pc = subgroupBase base)
    (valid : (fullStack s).Valid) :
    Included (BlsG2InSubgroup.RISCV64.scopeAt t) (scopeAt base s) := by
  refine ⟨?_, fun p a => .inl (predicate_region h valid p a)⟩
  intro p held
  rcases held with (code | ⟨k, v, atEntry, static⟩ | point) | owned
  · exact .inl (.inr (.inr (.inl (.inl ⟨t, pc, code⟩))))
  · exact .inl (.inr (.inr (.inl (.inr ⟨k, v, by rw [atEntry, pc], .inl (atEntry.symm ▸ static)⟩))))
  · rw [subgroup_point h] at point
    exact .inr (.inl (Core.riscv.inside _ valid .point p point))
  · exact .inr (.inl (predicate_region h valid p owned))

#print axioms ParserPosition.frame
#print axioms ParserPosition.point
#print axioms parser_shared
#print axioms parser_region
#print axioms parser_included
#print axioms predicate_region
#print axioms predicate_included

end Crypto.BlsG2Decode.RISCV64
