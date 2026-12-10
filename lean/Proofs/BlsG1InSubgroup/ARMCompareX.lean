import Proofs.BlsG1InSubgroup.ARMComparePublic
import Proofs.BlsG1InSubgroup.ARMCompareReference

set_option maxRecDepth 18000
set_option maxHeartbeats 12000000

namespace Crypto.BlsG1InSubgroup.ARM64

open Arm64 (State)
open Crypto.ARM64.Imported (caller_region_read)
open Crypto.ARM64.Linked (LinkedExecution)
open Crypto.BlsFp2Mul (fieldRegion fieldValue)
open Crypto.BlsFpSub.ARM64 (Reads)
open Crypto.BlsG1Add.ARM64 (boolWord ScanEffect)
open Crypto.BlsFp12Conjugate (slice_inside slice_valid)
open Crypto.HMACSHA256.ARM64 (decodedEvents)
open EthLib.Cryptography (FieldOps)
open EthLib.Cryptography.Bls (Fp G1)
open scoped EthLib.Cryptography.Bls.Fp

theorem plan_slot_read {base : Word} {initial s : State} (ctx : FieldPlanContext base initial s)
    (off : BitVec 12) (fit : off.toNat + 48 ≤ 336) :
    Reads s.mem (s.sp + off.zeroExtend 64) := by
  have placed : fieldRegion (s.sp + off.zeroExtend 64) = _ := local_field ctx.position off
  have endWithin : (1952 + off.toNat) + 48 ≤ (fullStack initial).bytes := by
    change _ ≤ 2384
    omega
  have valid := slice_valid _ _ _ ctx.memory.stackValid endWithin (by decide : 0 < 48)
  have readable (a : Word) (h : (fieldRegion (s.sp + off.zeroExtend 64)).Contains a) :=
    ctx.memory.stackRead a (slice_inside _ _ _ ctx.memory.stackValid endWithin (by decide) a (placed ▸ h))
  intro i
  have fits : i.val * 8 + 8 ≤ (fieldRegion (s.sp + off.zeroExtend 64)).bytes := by
    have := i.isLt
    change _ ≤ 48
    omega
  exact caller_region_read _ _ (placed.symm ▸ valid) readable _ _ fits

theorem FieldPlanContext.readonly {base : Word} {initial s t : State} {events}
    (ctx : FieldPlanContext base initial s) (path : LinkedExecution (wrapperImageAt base) s events t)
    (memory : t.mem = s.mem) (stack : t.sp = s.sp) (input : t.readReg64 .x19 = s.readReg64 .x19) :
    FieldPlanContext base initial t := by
  refine ⟨stack.trans ctx.position, input.trans ctx.source, path.keeps_code ctx.loaded,
    ctx.memory.after path, ctx.mulResources.after path ?_, ctx.addResources.after path ?_,
    ?_, ?_, ctx.betaAligned, ctx.codeAligned⟩
  · intro p _; rw [memory]
  · intro p _; rw [memory]
  · change ((t.sp &&& 15#64) == 0#64) = true
    rw [stack]
    exact ctx.stackAligned
  · rw [input]
    exact ctx.inputAligned

theorem Realizes.readonly {base : Word} {s t : State} {v : Values}
    (known : Realizes base s v)
    (memory : t.mem = s.mem) (stack : t.sp = s.sp) (input : t.readReg64 .x19 = s.readReg64 .x19) :
    Realizes base t v := by
  intro op slot value witness
  have address : op.location base t = op.location base s := by cases op <;> simp [Operand.location, stack, input]
  rw [memory, address]
  exact known op slot value witness

def compareX (p t : G1 Fp) : Bool :=
  FieldOps.beq ((G1.beta * p.x) * (t.z*t.z)) (t.x*(p.z*p.z))

structure XStage (base : Word) (initial s t : State) (p q : G1 Fp) : Prop where
  ctx : FieldPlanContext base initial t
  values : Realizes base t (xValues p q)
  pc : t.pc = base+352#64
  frame : ScanEffect s t 96#64
  live : t.status = .Running
  src : t.readReg64 .x19 = s.readReg64 .x19
  dst : t.readReg64 .x20 = s.readReg64 .x20
  infinity : t.readReg64 .x21 = s.readReg64 .x21
  guard : t.readReg64 .x22 = s.readReg64 .x22 &&& boolWord (compareX p q)

theorem x_stage {base : Word} {initial s : State} {p q : G1 Fp}
    (ctx : FieldPlanContext base initial s) (data : Realizes base s (xValues p q))
    (site : s.pc = base + 256#64) (live : s.status = .Running) :
    ∃ t, LinkedExecution (wrapperImageAt base) s (decodedEvents xMatches s) t ∧ XStage base initial s t p q := by
  have left : Reads s.mem (s.sp + 288#64) := plan_slot_read ctx 288 (by decide)
  have right : Reads s.mem (s.sp + 240#64) := plan_slot_read ctx 240 (by decide)
  obtain ⟨t, events, path, effect, input, output, flag, xGuard, trace⟩ :=
    x_compare site ctx.loaded live left right
  refine ⟨t, trace ▸ path, ctx.readonly path effect.mem effect.sp input,
    data.readonly effect.mem effect.sp input, ?_, effect, effect.live.trans live, input, output, flag, ?_⟩
  · rw [effect.pc, site, BitVec.add_assoc]; rfl
  · rw [xGuard]
    exact congrArg (fun v => s.readReg64 .x22 &&& boolWord v) (checked_x data)

theorem x_stage_trace {base : Word} {initialS initialT s t : State}
    (ctxS : FieldPlanContext base initialS s) (ctxT : FieldPlanContext base initialT t)
    (pc : s.pc = t.pc) (sp : s.sp = t.sp) :
    decodedEvents xMatches s = decodedEvents xMatches t := by
  rw [x_compare_observations s (plan_slot_read ctxS 288 (by decide)) (plan_slot_read ctxS 240 (by decide)),
    x_compare_observations t (plan_slot_read ctxT 288 (by decide)) (plan_slot_read ctxT 240 (by decide)), pc, sp]

end Crypto.BlsG1InSubgroup.ARM64
