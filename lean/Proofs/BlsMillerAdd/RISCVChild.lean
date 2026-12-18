import Proofs.BlsMillerAdd.RISCVChildResources

set_option autoImplicit false
set_option maxRecDepth 22000
set_option maxHeartbeats 830000

namespace Crypto.BlsMillerAdd.RISCV64

open Crypto.RISCV64 (CPU Addr Access)
open Crypto.HMACSHA256.RISCV64 (frameSlot)
open Crypto.BlsG2Double (pointValue readPoint)
open Crypto.BlsFp6Mul.RISCV64 (view view_mem restricted_read64)
open Crypto.BlsFp6Neg (readFp2)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsMiller (Layout Inputs PlanExecution)
open Crypto.BlsMiller.RISCV64 (lift_sum Context sumAnchor)
open Crypto.Keccak256 (byteLength)
open Crypto.BlsG2Add (riscvInstructions riscvReturnFetchSuffix)

def Suffix (base : Addr) (m : Arm64.Memory) : Prop :=
  ∀ i, (fits : i < riscvReturnFetchSuffix.size) →
    m.read8 (base + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
      riscvReturnFetchSuffix[i].toBitVec

variable {start child : CPU} {l : Layout} {own : Nat}

theorem SumSite.suffix (a : SumSite start l own child)
    (same : ∀ p, ¬BlsMiller.owned l own p → child.mem.cells p = start.mem.cells p)
    (h : Suffix (sumAnchor start).pc start.mem) : Suffix child.pc child.mem := by
  intro i fit
  rw [a.pc]
  refine Eq.trans ?_ (h i fit)
  let id : BlsMiller.RISCV64.Image true := .sum rfl .wrapper
  have b := a.ctx.bounds
  have n : i < 2 := fit
  have mem := Crypto.ARM64.Imported.caller_region_contains_offset _ (b.codeValid id)
    (byteLength riscvInstructions + i) (Nat.add_lt_add_left n _)
  have keep := same _ (fun hit => b.codeFixed id _ hit mem)
  change child.mem.cells ((sumAnchor start).pc + BitVec.ofNat 64 (byteLength riscvInstructions + i)) =
    start.mem.cells ((sumAnchor start).pc + BitVec.ofNat 64 (byteLength riscvInstructions + i)) at keep
  unfold Arm64.Memory.read8
  rw [keep]

namespace LinkedSum

open Crypto.Baseline (BorrowScope)
open Crypto.BlsG2Add (reference)
open Crypto.BlsG2Add.RISCV64 (Caller CallRoute Invocation SamePublic scopeAt initialPoint
  Image Path ReturnFacts layout clip native_call call_public route_count traceBound)

structure Route (s : CPU) (es : Trace) : Prop where
  record : ∃ (base : Addr) (inv : Invocation base) (out : CPU), SamePublic s inv.cpu ∧ CallRoute inv out es

theorem Route.count {s : CPU} {es : Trace} (a : Route s es) : es.length = traceBound := by
  obtain ⟨_,_,_,_,run⟩ := a.record
  exact route_count run

theorem Route.public {s t : CPU} {es fs : Trace} (a : Route s es) (b : Route t fs)
    (same : SamePublic s t) : es = fs := by
  obtain ⟨x,f,_,p,left⟩ := a.record
  obtain ⟨y,g,_,q,right⟩ := b.record
  have eq : x = y := f.pc.symm.trans (p.pc.symm.trans (same.pc.trans (q.pc.trans g.pc)))
  subst y
  exact call_public f g ⟨p.pc.symm.trans (same.pc.trans q.pc),p.sp.symm.trans (same.sp.trans q.sp),
    p.first.symm.trans (same.first.trans q.first),p.second.symm.trans (same.second.trans q.second),
    p.output.symm.trans (same.output.trans q.output),p.link.symm.trans (same.link.trans q.link)⟩ left right

structure Result (s out : CPU) (es : Trace) : Prop where
  path : Path s s es out
  abi : ReturnFacts s out
  status : out.reg 10#5 = 0#64
  platform : out.reg 3 = s.reg 3 ∧ out.reg 4 = s.reg 4
  value : pointValue out.mem (BlsG2Add.RISCV64.layout s).destination = BlsG2Add.reference (initialPoint s false) (initialPoint s true)
  frame : ∀ p, ¬(scopeAt s).exclusive p → out.mem.cells p = s.mem.cells p
  route : Route s es

private theorem view_point (scope : BorrowScope) (s : CPU) (p : Addr) :
    pointValue (view scope s).mem p = pointValue s.mem p := by
  simp only [pointValue, readFp2, readWords, view_mem, restricted_read64]

private theorem view_input (scope : BorrowScope) (s : CPU) (p : Addr) :
    readPoint (view scope s).mem p = readPoint s.mem p := by
  simp only [readPoint, readFp2, readWords, view_mem, restricted_read64]

theorem physical {base : Addr} (c : Caller base) : ∃ out es, Result c.cpu out es := by
  let localCall := clip c
  obtain ⟨localOut, events, path, transcript, serialResult⟩ := native_call localCall
  have initial : localCall.cpu = view (scopeAt c.cpu) c.cpu := rfl
  obtain ⟨physical, raw, viewed, unchanged⟩ := path.restore initial
  have placed : ∀ id : Image, id.addr localCall.cpu = id.addr c.cpu := by intro id; cases id <;> rfl
  have physicalPath : Path c.cpu c.cpu events physical := raw.rebase placed
  have localValue := serialResult.value
  change pointValue localOut.mem (BlsG2Add.RISCV64.layout c.cpu).destination =
    BlsG2Add.reference (initialPoint localCall.cpu false) (initialPoint localCall.cpu true) at localValue
  rw [viewed, view_point, initial] at localValue
  simp only [initialPoint, view_input] at localValue
  have status := serialResult.status
  rw [viewed] at status
  have physicalStatus : physical.reg 10#5 = 0#64 := status
  have localABI := serialResult.caller
  rw [viewed] at localABI
  have serialABI : ReturnFacts c.cpu physical := ⟨localABI.pc, localABI.sp, localABI.saved⟩
  have physicalPlatform : physical.reg 3 = c.cpu.reg 3 ∧ physical.reg 4 = c.cpu.reg 4 :=
    ⟨physicalPath.platform c.placed _ (.inl rfl), physicalPath.platform c.placed _ (.inr rfl)⟩
  exact ⟨physical,events,physicalPath,serialABI,physicalStatus,physicalPlatform,localValue,unchanged,
    ⟨base,localCall,localOut,⟨rfl,rfl,rfl,rfl,rfl,rfl⟩,transcript⟩⟩

end LinkedSum

theorem SumSite.run (a : SumSite start l own child) {m n : Arm64.Memory}
    (steps : PlanExecution l stages m n) (h : Inputs l m) (stage : Staged l n child.mem)
    (suffix : Suffix child.pc child.mem) :
    ∃ out es, LinkedSum.Result child out es := by
  let call : BlsG2Add.RISCV64.Caller child.pc := ⟨a.resources steps h stage,suffix⟩
  exact LinkedSum.physical call

#print axioms SumSite.suffix
#print axioms LinkedSum.Route.count
#print axioms LinkedSum.Route.public
#print axioms LinkedSum.physical
#print axioms SumSite.run

end Crypto.BlsMillerAdd.RISCV64
