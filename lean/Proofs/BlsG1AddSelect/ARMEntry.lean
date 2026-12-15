import Proofs.BlsG1AddSelect.Inputs
import Proofs.BlsG1Add.ARMStandardSelectorTrace

set_option autoImplicit false
set_option maxRecDepth 19000
set_option maxHeartbeats 5400000

namespace Crypto.BlsG1AddSelect.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported Crypto.Baseline
open Crypto.Poly1305 (Word)
open Crypto.BlsG1Add.ARM64 (Candidate FillRights PredicateFacts PredicateRights SelectionRights
  SelectorPrepared destination infinityDst locate_pool poolEntry poolPtr pool_position predicates readyLoop)
open Crypto.BlsG1Add.Standard.ARM64 hiding Invocation scopeAt
open Crypto.BlsG1Double (pointRegion)
open Crypto.BlsFpNeg (modulus)
open Crypto.BlsFpNeg.ARM64 (readWords)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.HMACSHA256.ARM64 (ScopedPermissions)
open Crypto.BlsFp12Conjugate (slice slice_valid slice_inside copiedRegion)

def bodyLayout (s : State) : Layout :=
  ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2,s.readReg64 .x3⟩

def bodyScope (base : Word) (s : State) : BorrowScope where
  shared p := (imageRegion base .selector).Contains p ∨ (onePool base).Contains p ∨
    (∃ second, (pointRegion ((bodyLayout s).input second)).Contains p)
  exclusive p := (bodyLayout s).workspace.Contains p

structure BodyInvocation (base : Word) where
  cpu : State
  pc : cpu.pc = selectorBase base+8#64
  live : cpu.status = .Running
  code : (Image.selector.program base).CodeLoaded cpu.mem
  resources : Resources (bodyLayout cpu)
  codeValid : (imageRegion base .selector).Valid
  poolValid : (onePool base).Valid
  poolApart : (bodyLayout cpu).workspace.Disjoint (onePool base)
  outPool : (pointRegion (bodyLayout cpu).out).Disjoint (onePool base)
  workCode : (bodyLayout cpu).workspace.Disjoint (imageRegion base .selector)
  outCode : (pointRegion (bodyLayout cpu).out).Disjoint (imageRegion base .selector)
  aligned : cpu.spAligned = true
  returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAlignment : ∀ side, ((bodyLayout cpu).input side).toNat % 8 = 0
  outAlignment : (bodyLayout cpu).out.toNat % 8 = 0
  workAlignment : (bodyLayout cpu).work.toNat % 8 = 0
  readInput : ∀ side p, (pointRegion ((bodyLayout cpu).input side)).Contains p → cpu.mem.canRead p 1 = true
  readHead : ∀ p, (bodyLayout cpu).workHead.Contains p → cpu.mem.canRead p 1 = true
  readEnd : ∀ p, (bodyLayout cpu).workEnd.Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  writeInfinity : ∀ p, (bodyLayout cpu).infinity.Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (pointRegion (bodyLayout cpu).out).Contains p → cpu.mem.canWrite p 1 = true
  one : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  permissions : ScopedPermissions (bodyScope base cpu) cpu.mem
  workspace : Workspace (bodyLayout cpu) cpu.mem

private theorem head_valid {base : Word} (c : BodyInvocation base) : (bodyLayout c.cpu).workHead.Valid :=
  slice_valid _ 0 432 c.resources.workspace (by change 432 ≤ 720; decide) (by decide)

private theorem end_valid {base : Word} (c : BodyInvocation base) : (bodyLayout c.cpu).workEnd.Valid :=
  slice_valid _ 576 144 c.resources.workspace (by change 720 ≤ 720; decide) (by decide)

private theorem head_read {base : Word} (c : BodyInvocation base) (off : Nat) (fits : off+48 ≤ 432) :
    Reads c.cpu.mem ((bodyLayout c.cpu).work+BitVec.ofNat 64 off) := by
  intro j
  change c.cpu.mem.canRead ((bodyLayout c.cpu).work+BitVec.ofNat 64 off+BitVec.ofNat 64 (j.val*8)) 8 = true
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have read := caller_region_read c.cpu.mem (bodyLayout c.cpu).workHead (head_valid c) c.readHead
    (off+j.val*8) 8 (by change _ ≤ 432; have := j.isLt; omega)
  simpa [Layout.workHead,Layout.workspace,slice] using read

private theorem input_z {base : Word} (c : BodyInvocation base) (side : Bool) :
    Reads c.cpu.mem (((bodyLayout c.cpu).input side)+96#64) := by
  intro j
  change c.cpu.mem.canRead (((bodyLayout c.cpu).input side)+BitVec.ofNat 64 96+BitVec.ofNat 64 (j.val*8)) 8 = true
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  exact caller_region_read _ _ (c.resources.inputs side) (c.readInput side) _ _
    (by change _ ≤ 144; have := j.isLt; omega)

theorem predicates_allowed {base : Word} (c : BodyInvocation base) : PredicateRights c.cpu :=
  ⟨head_read c 192 (by decide),head_read c 240 (by decide),
    head_read c 96 (by decide),head_read c 144 (by decide),input_z c false,input_z c true⟩

theorem pool_located {base : Word} (c : BodyInvocation base) (f : PredicateFacts c.cpu (predicates c.cpu)) :
    poolPtr (poolEntry c.cpu) = (onePool base).base ∧
      infinityDst (poolEntry c.cpu) = (bodyLayout c.cpu).work ∧ (poolEntry c.cpu).mem = c.cpu.mem := by
  have pool := pool_position c.cpu
  refine ⟨?_,pool.2.trans (f.keep.regs 3 (by decide)),(locate_pool (predicates c.cpu)).2.2.1.trans f.effect.mem⟩
  rw [pool.1,f.effect.pc,c.pc]
  unfold selectorBase onePool
  simp only [BitVec.sub_eq_add_neg,BitVec.add_assoc]
  rfl

theorem fill_allowed {base : Word} (c : BodyInvocation base) (f : PredicateFacts c.cpu (predicates c.cpu)) :
    FillRights (poolEntry c.cpu) := by
  obtain ⟨pool, dst, memory⟩ := pool_located c f
  refine ⟨?_,?_,?_,?_,?_⟩
  · rw [pool]; exact c.poolValid
  · rw [dst]; exact infinity_valid c.resources
  · rw [dst,pool]
    exact fun p hit => c.poolApart p ⟨infinity_inside c.resources p hit.1,hit.2⟩
  · intro j
    rw [pool,memory]
    exact caller_region_read _ _ c.poolValid c.readPool _ _
      (by change _ ≤ 48; have := j.isLt; omega)
  · intro j
    rw [dst,memory]
    exact caller_region_write _ _ (infinity_valid c.resources) c.writeInfinity _ _
      (by change _ ≤ 144; have := j.isLt; omega)

private theorem points_in_head {base : Word} (c : BodyInvocation base) (off : Nat)
    (fits : off+144 ≤ 432) (p : Word) (hit : (pointRegion ((bodyLayout c.cpu).work+BitVec.ofNat 64 off)).Contains p) :
    (bodyLayout c.cpu).workHead.Contains p :=
  slice_inside (bodyLayout c.cpu).workHead off 144 (head_valid c) fits (by decide) p
    (by simpa [Layout.workHead,Layout.workspace,pointRegion,slice] using hit)

theorem loop_allowed {base : Word} (c : BodyInvocation base) {events : List InstructionObservation}
    (path : FamilyPath base c.cpu events (readyLoop c.cpu))
    (a : SelectorPrepared c.cpu (predicates c.cpu) (readyLoop c.cpu)) : SelectionRights (readyLoop c.cpu) := by
  have valid (which : Candidate) : (copiedRegion (which.address (readyLoop c.cpu)) 18).Valid := by
    cases which <;> dsimp only [Candidate.address]
    · rw [a.first]; exact c.resources.inputs false
    · rw [a.second]; exact c.resources.inputs true
    · rw [a.generic]; exact copy_point_valid c.resources 576 (by decide)
    · rw [a.doubled]; exact copy_point_valid c.resources 288 (by decide)
    · rw [a.infinity]; exact infinity_valid c.resources
  have outValid : (copiedRegion (destination (readyLoop c.cpu)) 18).Valid := by rw [a.dst]; exact c.resources.out
  refine ⟨valid,outValid,?_,?_,?_⟩
  · intro which
    cases which <;> dsimp only [Candidate.address] <;> rw [a.dst]
    · rw [a.first]; exact c.resources.aliases false
    · rw [a.second]; exact c.resources.aliases true
    · left; rw [a.generic]; exact c.resources.outputAt
    · right; rw [a.doubled]; exact c.resources.out_after 288 (by decide)
    · right; rw [a.infinity]; simpa using c.resources.out_after 0 (by decide)
  · intro which j
    apply family_keeps_read path
    refine caller_region_read _ _ (valid which) ?_ _ _
      (by change 8*j.val+8 ≤ 144; have := j.isLt; omega)
    intro p hit
    cases which <;> dsimp only [Candidate.address] at hit
    · rw [a.first] at hit; exact c.readInput false p hit
    · rw [a.second] at hit; exact c.readInput true p hit
    · rw [a.generic] at hit; exact c.readEnd p hit
    · rw [a.doubled] at hit; exact c.readHead p (points_in_head c 288 (by decide) p hit)
    · rw [a.infinity] at hit; exact c.readHead p (points_in_head c 0 (by decide) p (by simpa using hit))
  · intro j
    have before : c.cpu.mem.canWrite (destination (readyLoop c.cpu)+BitVec.ofNat 64 (8*j.val)) 8 = true := by
      rw [a.dst]
      exact caller_region_write _ _ c.resources.out c.writeOut _ _
        (by change 8*j.val+8 ≤ 144; have := j.isLt; omega)
    apply (allPerm_true_iff _ _ _ _).mpr
    intro i hi
    rw [path.keeps_permissions]
    exact (allPerm_true_iff _ _ _ _).mp before i hi

def layout (s : State) : Layout :=
  ⟨s.readReg64 .x0,s.readReg64 .x1,s.readReg64 .x2+576#64,s.readReg64 .x2⟩

theorem body_layout (s : State) : bodyLayout (selectorBody s) = layout s := by
  have f := selector_entry s
  unfold bodyLayout layout
  rw [f.first,f.second,f.work,f.dst]

def scopeAt (base : Word) (s : State) : BorrowScope where
  shared p := (imageRegion base .selector).Contains p ∨ (onePool base).Contains p ∨
    (∃ second, (pointRegion ((layout s).input second)).Contains p)
  exclusive p := (layout s).workspace.Contains p

structure Invocation (base : Word) where
  cpu : State
  pc : cpu.pc = selectorBase base
  live : cpu.status = .Running
  code : (Image.selector.program base).CodeLoaded cpu.mem
  resources : Resources (layout cpu)
  codeValid : (imageRegion base .selector).Valid
  poolValid : (onePool base).Valid
  poolApart : (layout cpu).workspace.Disjoint (onePool base)
  outPool : (pointRegion (layout cpu).out).Disjoint (onePool base)
  workCode : (layout cpu).workspace.Disjoint (imageRegion base .selector)
  outCode : (pointRegion (layout cpu).out).Disjoint (imageRegion base .selector)
  aligned : cpu.spAligned = true
  returnAlignment : (cpu.readReg64 .lr).toNat % 4 = 0
  inputAlignment : ∀ side, ((layout cpu).input side).toNat % 8 = 0
  outAlignment : (layout cpu).out.toNat % 8 = 0
  workAlignment : (layout cpu).work.toNat % 8 = 0
  readInput : ∀ side p, (pointRegion ((layout cpu).input side)).Contains p → cpu.mem.canRead p 1 = true
  readHead : ∀ p, (layout cpu).workHead.Contains p → cpu.mem.canRead p 1 = true
  readEnd : ∀ p, (layout cpu).workEnd.Contains p → cpu.mem.canRead p 1 = true
  readPool : ∀ p, (onePool base).Contains p → cpu.mem.canRead p 1 = true
  writeInfinity : ∀ p, (layout cpu).infinity.Contains p → cpu.mem.canWrite p 1 = true
  writeOut : ∀ p, (pointRegion (layout cpu).out).Contains p → cpu.mem.canWrite p 1 = true
  one : (readWords cpu.mem (onePool base).base).value = 2^384 % modulus
  permissions : ScopedPermissions (scopeAt base cpu) cpu.mem
  workspace : Workspace (layout cpu) cpu.mem

theorem body_scope {base : Word} (c : Invocation base) : bodyScope base (selectorBody c.cpu) = scopeAt base c.cpu := by
  unfold bodyScope scopeAt
  rw [body_layout]

def Invocation.body {base : Word} (c : Invocation base) : BodyInvocation base := by
  have f := selector_entry c.cpu
  refine {
    cpu := selectorBody c.cpu
    pc := f.pc.trans (congrArg (·+8#64) c.pc)
    live := f.live.trans c.live
    code := ?_
    resources := ?_
    codeValid := c.codeValid
    poolValid := c.poolValid
    poolApart := ?_
    outPool := ?_
    workCode := ?_
    outCode := ?_
    aligned := ?_
    returnAlignment := ?_
    inputAlignment := ?_
    outAlignment := ?_
    workAlignment := ?_
    readInput := ?_
    readHead := ?_
    readEnd := ?_
    readPool := ?_
    writeInfinity := ?_
    writeOut := ?_
    one := ?_
    permissions := ?_
    workspace := ?_
  }
  · rw [f.memory]; exact c.code
  · rw [body_layout]; exact c.resources
  · rw [body_layout]; exact c.poolApart
  · rw [body_layout]; exact c.outPool
  · rw [body_layout]; exact c.workCode
  · rw [body_layout]; exact c.outCode
  · change ((selectorBody c.cpu).sp &&& 15#64 == 0) = true
    rw [f.sp]; exact c.aligned
  · rw [f.link]; exact c.returnAlignment
  · rw [body_layout]; exact c.inputAlignment
  · rw [body_layout]; exact c.outAlignment
  · rw [body_layout]; exact c.workAlignment
  · rw [body_layout,f.memory]; exact c.readInput
  · rw [body_layout,f.memory]; exact c.readHead
  · rw [body_layout,f.memory]; exact c.readEnd
  · rw [f.memory]; exact c.readPool
  · rw [body_layout,f.memory]; exact c.writeInfinity
  · rw [body_layout,f.memory]; exact c.writeOut
  · rw [f.memory]; exact c.one
  · rw [f.memory,body_scope c]; exact c.permissions
  · rw [body_layout,f.memory]; exact c.workspace

end Crypto.BlsG1AddSelect.ARM64
